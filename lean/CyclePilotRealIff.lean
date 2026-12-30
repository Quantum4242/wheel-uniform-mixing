import CyclePilotRealAll

open scoped BigOperators
namespace CyclePilotProjection
open AddChar Finset
variable {N : ℕ} [NeZero N]

/-- Replace any finite integer word by its multiplicity coefficient array. -/
theorem word_pair {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (r : ι → ZMod N) (a : ι → ℤ) (f : ZMod N → A) :
    pair (fun j => ∑ i, if r i=j then a i else 0) f = ∑ i, a i • f (r i) := by
  classical
  unfold pair
  simp_rw [sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_smul]

theorem eigenvalue_fibre_sum (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (j : ZMod N) :
    ∑ l : Fin p, CyclePilotFourier.eigenvalue (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  let q := N/p
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd) hp.pos
  have hprim : IsPrimitiveRoot (chi (q:ZMod N)) p := by
    rw [← chi_one_pow]
    have hζ : IsPrimitiveRoot (chi (1:ZMod N)) (q*p) := by
      simpa only [q, Nat.div_mul_cancel hd] using (chi_one_primitive (N:=N))
    exact IsPrimitiveRoot.pow (a:=q) (b:=p) (Nat.mul_pos hq hp.pos) hζ rfl
  have hneg : IsPrimitiveRoot (chi (-(q:ZMod N))) p := by
    change IsPrimitiveRoot (ZMod.stdAddChar (-(q:ZMod N))) p
    rw [map_neg_eq_inv]
    exact hprim.inv
  have hsum (k t : ZMod N) (ht : IsPrimitiveRoot (chi t) p) :
      ∑ l : Fin p, chi (k+(l:ℕ) • t)=0 := by
    calc
      _ = chi k * ∑ l : Fin p, chi t ^ (l:ℕ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l hl
        change ZMod.stdAddChar (k+(l:ℕ) • t) = ZMod.stdAddChar k * ZMod.stdAddChar t ^ (l:ℕ)
        rw [map_add_eq_mul, map_nsmul_eq_pow]
      _ = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => chi t ^ l) p,
          ht.geom_sum_eq_zero hp.one_lt, mul_zero]
  unfold CyclePilotFourier.eigenvalue
  rw [sum_add_distrib]
  have h₁ := hsum j (q:ZMod N) hprim
  have h₂ := hsum (-j) (-(q:ZMod N)) hneg
  change (∑ l : Fin p, chi (j+(l:ℕ) • (q:ZMod N))) +
    (∑ l : Fin p, chi (-(j+(l:ℕ) • (q:ZMod N)))) = 0
  simp only [smul_neg] at h₂
  simp only [neg_add]
  rw [h₁, h₂, add_zero]

/-- All integer spectral relations are preserved precisely when the three
local label tests hold. The necessity uses finite words through word_pair,
so it does not require fibre injectivity or a special choice of basis. -/
theorem real_relation_all_orders_iff {A : Type*} [AddCommGroup A]
    (hN : 1<N) (f : ZMod N → A) :
    (∀ v : ZMod N → ℤ, (∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j)=0 →
      pair v f=0) ↔
    (∀ j, f (-j)=f j) ∧
    (∀ p : ℕ, Nat.Prime p → p∣N → ∀ j,
      ∑ l : Fin p, f (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) ∧
    (∀ j, CyclePilotFourier.eigenvalue j=0 → f j=0) := by
  classical
  constructor
  · intro H
    have hw {ι : Type} [Fintype ι] (r : ι → ZMod N) (a : ι → ℤ)
        (ha : ∑ i, (a i:ℂ)*CyclePilotFourier.eigenvalue (r i)=0) :
        ∑ i, a i • f (r i)=0 := by
      let v : ZMod N → ℤ := fun j => ∑ i, if r i=j then a i else 0
      have hv : ∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j=0 := by
        have ha' : ∑ i, a i • CyclePilotFourier.eigenvalue (r i)=0 := by
          simpa only [zsmul_eq_mul] using ha
        simpa only [pair, zsmul_eq_mul, v] using
          (word_pair r a CyclePilotFourier.eigenvalue).trans ha'
      exact (word_pair r a f).symm.trans (H v hv)
    refine ⟨?_,?_,?_⟩
    · intro j
      have h := hw (fun i : Fin 2 => if i=0 then -j else j)
        (fun i => if i=0 then 1 else -1) (by
          simp [Fin.sum_univ_two, CyclePilotFourier.eigenvalue, add_comm]; abel)
      apply sub_eq_zero.mp
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using h
    · intro p hp hd j
      simpa using hw (fun l : Fin p => j+(l:ℕ) • ((N/p:ℕ):ZMod N))
        (fun _ => 1) (by simpa using eigenvalue_fibre_sum p hp hd j)
    · intro j hj
      simpa using hw (fun _ : Unit => j) (fun _ => 1) (by simp [hj])
  · rintro ⟨hs,hf,hz⟩ v hv
    exact real_relation_all_orders hN v f hv hs hf hz

#print axioms word_pair
#print axioms eigenvalue_fibre_sum
#print axioms real_relation_all_orders_iff
end CyclePilotProjection

