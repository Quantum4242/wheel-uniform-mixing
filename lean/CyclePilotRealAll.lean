import CyclePilotRealDyadic

open scoped BigOperators
namespace CyclePilotProjection
open AddChar

/-- The actual half-rotation of the standard additive character is −1. -/
theorem half_chi_neg_one {m : ℕ} [NeZero (m*2)] :
    chi (m:ZMod (m*2)) = -1 := by
  have hm : 0<m := by
    have h := NeZero.ne (m*2)
    omega
  have hne : (m:ZMod (m*2)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : m<m*2), ZMod.val_zero] at hv
    omega
  have hχne : chi (m:ZMod (m*2)) ≠ 1 := by
    intro h
    apply hne
    apply ZMod.injective_stdAddChar
    exact h.trans (ZMod.stdAddChar (N:=m*2)).map_zero_eq_one.symm
  have hs : chi (m:ZMod (m*2))*chi (m:ZMod (m*2))=1 := by
    change ZMod.stdAddChar (m:ZMod (m*2)) * ZMod.stdAddChar (m:ZMod (m*2)) = 1
    rw [← map_add_eq_mul, half_cast_add_self, map_zero_eq_one]
  have hz : (chi (m:ZMod (m*2))-1)*(chi (m:ZMod (m*2))+1)=0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hz with hh|hh
  · exact False.elim (hχne (sub_eq_zero.mp hh))
  · exact eq_neg_of_add_eq_zero_left hh

theorem half_reflection_zero_eigenvalue {m : ℕ} [NeZero (m*2)]
    (j : ZMod (m*2)) (h : j+(m:ZMod (m*2))= -j) :
    CyclePilotFourier.eigenvalue j = 0 := by
  unfold CyclePilotFourier.eigenvalue
  rw [← h]
  change ZMod.stdAddChar j + ZMod.stdAddChar (j+(m:ZMod (m*2))) = 0
  rw [map_add_eq_mul]
  change chi j + chi j*chi (m:ZMod (m*2)) = 0
  rw [half_chi_neg_one]
  ring

/-- All cyclic orders N>1: true adjacency-eigenvalue relations preserve
every symmetric prime-fibre-zero label vanishing at zero eigenvalues.
No assumption on torsion in the label group. -/
theorem real_relation_all_orders {N : ℕ} [NeZero N] {A : Type*} [AddCommGroup A]
    (hN : 1 < N) (v : ZMod N → ℤ) (f : ZMod N → A)
    (hv : ∑ j, (v j : ℂ) * CyclePilotFourier.eigenvalue j = 0)
    (hs : ∀ j, f (-j)=f j)
    (hf : ∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ j,
      ∑ l : Fin p, f (j+(l:ℕ) • ((N/p:ℕ):ZMod N)) = 0)
    (hzero : ∀ j, CyclePilotFourier.eigenvalue j=0 → f j=0) :
    pair v f = 0 := by
  by_cases hex : ∃ p : ℕ, Nat.Prime p ∧ p ∣ N ∧ p≠2
  · obtain ⟨p,hp,hd,hne⟩ := hex
    obtain ⟨h,hh⟩ := hp.odd_of_ne_two hne
    have h' : p=2*h+1 := by omega
    subst p
    exact real_relation_with_odd_prime hN h hp hd v f hv hs hf
  · have hp2 (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) : p=2 := by
      by_contra hn
      exact hex ⟨p,hp,hd,hn⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
    have h2 : 2∣N := by simpa only [hp2 p hp hd] using hd
    obtain ⟨m,hm⟩ := h2
    have hm' : N=m*2 := by omega
    clear hm
    subst N
    apply real_relation_only_two hp2 v f hv hs
    · intro j
      have hh := hf 2 Nat.prime_two (by omega : 2∣m*2) j
      have hdiv : m*2/2=m := by omega
      simp only [hdiv, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        zero_nsmul, one_nsmul, add_zero] at hh
      exact eq_neg_of_add_eq_zero_right hh
    · intro j hj
      exact hzero j (half_reflection_zero_eigenvalue j hj)

#print axioms half_chi_neg_one
#print axioms half_reflection_zero_eigenvalue
#print axioms real_relation_all_orders

end CyclePilotProjection

