import CyclePilotPowerAxis
import CyclePilotCoreMarginLaw
import CyclePilotWordExpectation

/-! A legal phase array over a coprime odd base and a newly introduced
prime follows from exactly the local column/row fibre conditions. -/
noncomputable section
namespace CyclePilotPrimeIntroCRT
open scoped BigOperators
open Finset CyclePilotAxis CyclePilotProjection CyclePilotCorrelation
open CyclePilotPhaseCriterion CyclePilotCharacterWindow CyclePilotWordExpectation
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]

def Harmonic {A : Type*} [AddCommGroup A] (f : ZMod m→A) : Prop :=
  ∀ r : ℕ,r.Prime → r∣m → ∀ j,∑ l : Fin r,f (j+(l:ℕ) • ((m/r:ℕ):ZMod m))=0

theorem legal_harmonic (hm : 1<m) (z : ZMod m→Circle) (hz : legal lam z) :
    Harmonic (fun j=>Additive.ofMul (z j)) := by
  have hs := legal_sound lam z hz
  have hrel (v : ZMod m→ℤ) (hv : ∑ j,(v j:ℂ)*CyclePilotFourier.eigenvalue j=0) :
      pair v (fun j=>Additive.ofMul (z j))=0 := by
    apply hs v
    simp_rw [eigenvalue_real] at hv
    exact_mod_cast hv
  exact ((real_relation_all_orders_iff hm _).mp hrel).2.1

private theorem scaled_harmonic {A : Type*} [AddCommGroup A] (f : ZMod m→A)
    (hf : Harmonic f) (r c : ℕ) (hr : r.Prime) (hrm : r∣m) (hrc : ¬r∣c) (j : ZMod m) :
    ∑ l : Fin r, f (j+(l:ℕ) • (((m/r)*c:ℕ):ZMod m))=0 := by
  obtain ⟨q,hq⟩ := hrm
  have hm : m=q*r := hq.trans (Nat.mul_comm r q)
  clear hq
  subst m
  letI : NeZero r := ⟨hr.ne_zero⟩
  have hdiv : q*r/r=q := Nat.mul_div_cancel _ hr.pos
  rw [hdiv,scaled_top_fibre_sum r q c hr hrc f j]
  simpa only [hdiv] using hf r hr (dvd_mul_left _ _) j

def crt (hc : m.Coprime p) : ZMod (m*p) ≃+* (ZMod m×ZMod p) := ZMod.chineseRemainder hc

theorem column_array_sound {A : Type*} [AddCommGroup A]
    (hm : 1<m) (hp : p.Prime) (ho : Odd (m*p)) (hc : m.Coprime p)
    (f : ZMod m→ZMod p→A)
    (hneg : ∀ i j,f (-i) (-j)=f i j)
    (hcol : ∀ j,Harmonic (fun i=>f i j))
    (hrow : ∀ i,∑ j,f i j=0) :
    sound lam (fun x : ZMod (m*p)=>(f (crt hc x).1 (crt hc x).2)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hN : 1<m*p := by have := Nat.le_mul_of_pos_right m hp.pos; omega
  let g (x : ZMod (m*p)) := f (crt hc x).1 (crt hc x).2
  have hs : ∀ x,g (-x)=g x := by
    intro x
    simp only [g,map_neg,Prod.fst_neg,Prod.snd_neg,hneg]
  have hmove (x : ZMod (m*p)) (r l : ℕ) :
      crt hc (x+l • ((m*p/r:ℕ):ZMod (m*p))) =
        ((crt hc x).1+l • ((m*p/r:ℕ):ZMod m),
         (crt hc x).2+l • ((m*p/r:ℕ):ZMod p)) := by
    rw [map_add,map_nsmul,map_natCast]
    rfl
  have hf (r : ℕ) (hr : r.Prime) (hd : r∣m*p) (x : ZMod (m*p)) :
      ∑ l : Fin r,g (x+(l:ℕ) • ((m*p/r:ℕ):ZMod (m*p)))=0 := by
    by_cases he:r=p
    · subst r
      have hdv : m*p/p=m := Nat.mul_div_cancel m hp.pos
      have hunit : (m:ZMod p)≠0 := by
        intro h
        have hpm := (ZMod.natCast_eq_zero_iff _ _).mp h
        exact (hp.coprime_iff_not_dvd.mp hc.symm) hpm
      let e : Fin p ≃ ZMod p := (finResidue p).trans
        ((Equiv.mulRight₀ (m:ZMod p) hunit).trans (Equiv.addLeft ((crt hc x).2)))
      calc
        _ = ∑ l : Fin p, f (crt hc x).1 (e l) := by
          apply sum_congr rfl
          intro l hl
          dsimp [g,e]
          rw [hmove,hdv,ZMod.natCast_self,nsmul_zero,add_zero,finResidue_apply,nsmul_eq_mul]
          rfl
        _ = _ := (e.sum_comp (fun j=>f (crt hc x).1 j)).trans (hrow _)
    · have hrm : r∣m := (hr.dvd_mul.mp hd).resolve_right
        (fun h=>he ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
      have hrc : ¬r∣p := fun h=>he ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
      have hdv : m*p/r=(m/r)*p := by
        apply Nat.eq_of_mul_eq_mul_right hr.pos
        rw [Nat.div_mul_cancel hd]
        calc
          m*p = ((m/r)*r)*p := by rw [Nat.div_mul_cancel hrm]
          _ = (m/r)*p*r := by ring
      calc
        _ = ∑ l : Fin r,f ((crt hc x).1+(l:ℕ) • (((m/r)*p:ℕ):ZMod m)) (crt hc x).2 := by
          apply sum_congr rfl
          intro l hl
          dsimp [g]
          rw [hmove,hdv]
          norm_num [Nat.cast_mul,ZMod.natCast_self]
        _ = 0 := scaled_harmonic _ (hcol _) _ _ hr hrm hrc _
  intro w hw
  apply (real_relation_all_orders_iff hN g).2 ⟨hs,hf,
    fun x hx => False.elim (odd_eigenvalue_ne_zero ho x hx)⟩ w
  simp_rw [eigenvalue_real]
  exact_mod_cast hw

theorem column_array_legal (hm : 1<m) (hp : p.Prime) (ho : Odd (m*p)) (hc : m.Coprime p)
    (f : ZMod m→ZMod p→Additive Circle)
    (hneg : ∀ i j,f (-i) (-j)=f i j)
    (hcol : ∀ j,Harmonic (fun i=>f i j))
    (hrow : ∀ i,∑ j,f i j=0) :
    legal lam (fun x : ZMod (m*p)=>(f (crt hc x).1 (crt hc x).2).toMul) := by
  intro w hw
  have h := column_array_sound hm hp ho hc f hneg hcol hrow w hw
  have hh := congrArg Additive.toMul h
  let z := fun x : ZMod (m*p)=>(f (crt hc x).1 (crt hc x).2).toMul
  have htag : (tag (fun x=>Additive.ofMul (z x)) w).toMul=1 := by
    exact hh
  rw [tag_phase] at htag
  exact htag

#print axioms legal_harmonic
#print axioms column_array_sound
#print axioms column_array_legal
end CyclePilotPrimeIntroCRT
