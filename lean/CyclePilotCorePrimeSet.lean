import CyclePilotUnifiedCoreBudget
import Mathlib.Data.Finset.Lattice.Fold

open scoped BigOperators
namespace CyclePilotUnifiedCoreBudget

private theorem smallMem {p : ℕ} (hp : p ∈ smallPrimes) : p ≤ 500 ∧ 103 ≤ p := by
  have h := Finset.mem_filter.mp hp
  have hl := Finset.mem_range.mp h.1
  exact ⟨by omega, h.2.1⟩

private theorem termNonneg {p : ℕ} (hp : 103 ≤ p) : 0 ≤ term p := by
  have h : (103:ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (0:ℚ) ≤ p := by linarith
  have h2 : 0 ≤ (p:ℚ)-a := by unfold a; linarith
  exact div_nonneg (by norm_num) (mul_nonneg h1 h2)

/-- No analytic prime-number estimate is needed: dominate an arbitrary finite prime set
by the explicitly checked short interval and two telescoping finite progressions. -/
theorem selectedPrimeBound (s : Finset ℕ) (h : ∀ p ∈ s, 103 ≤ p ∧ Nat.Prime p) :
    ∑ p ∈ s, term p < (47:ℚ)/20000 := by
  let k := s.sup id + 1
  let P := (Finset.range k).image (fun j => 503+6*j)
  let Q := (Finset.range k).image (fun j => 505+6*j)
  have hs : s ⊆ (smallPrimes ∪ P) ∪ Q := by
    intro p hp
    have hp' := h p hp
    by_cases h500 : p ≤ 500
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; left
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), hp'⟩
    have hmod2 := (hp'.2.mod_two_eq_one_iff_ne_two).2 (by omega)
    have hmod3 : p%3 ≠ 0 := by
      intro hz
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hz) (by decide) (by omega) hp'.2
    have hmod6 : p%6=5 ∨ p%6=1 := by omega
    have hkp : p < k := by
      have hw : p ≤ s.sup id := Finset.le_sup (f:=id) hp
      dsimp [k]; omega
    rcases hmod6 with h5 | h1
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; right
      apply Finset.mem_image.mpr
      refine ⟨(p-503)/6, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_image.mpr
      refine ⟨(p-505)/6, Finset.mem_range.mpr (by omega), ?_⟩
      omega
  have hd1 : Disjoint smallPrimes P := by
    rw [Finset.disjoint_left]
    intro p hp hP
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hP
    have hl := (smallMem hp).1
    omega
  have hd2 : Disjoint (smallPrimes ∪ P) Q := by
    rw [Finset.disjoint_left]
    intro p hp hQ
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hQ
    rcases Finset.mem_union.mp hp with hp | hp
    · have hl := (smallMem hp).1; omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp; omega
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg (f:=term) hs (by
    intro p hp _
    apply termNonneg
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact (smallMem hp).2
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp; omega
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp; omega)
  rw [Finset.sum_union hd2, Finset.sum_union hd1] at hbound
  have hP : ∑ p ∈ P, term p = ∑ j ∈ Finset.range k, term (503+6*j) := by
    apply Finset.sum_image
    intro i _ j _ he; change 503+6*i=503+6*j at he; omega
  have hQ : ∑ p ∈ Q, term p = ∑ j ∈ Finset.range k, term (505+6*j) := by
    apply Finset.sum_image
    intro i _ j _ he; change 505+6*i=505+6*j at he; omega
  rw [hP,hQ] at hbound
  exact lt_of_le_of_lt hbound (uniformFiniteBound k k)

#print axioms selectedPrimeBound
end CyclePilotUnifiedCoreBudget
