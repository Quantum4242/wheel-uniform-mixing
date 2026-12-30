import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace ProductResonance

noncomputable section

variable {ι : Type*} [Fintype ι]

structure Law (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def Law.avg (L : Law ι) (f : ι → ℝ) : ℝ :=
  ∑ i, L.weight i * f i

theorem Law.avg_const (L : Law ι) (c : ℝ) : L.avg (fun _ => c) = c := by
  unfold Law.avg
  rw [← Finset.sum_mul, L.total, one_mul]

theorem Law.avg_add (L : Law ι) (f g : ι → ℝ) :
    L.avg (fun i => f i + g i) = L.avg f + L.avg g := by
  simp only [Law.avg, mul_add, Finset.sum_add_distrib]

theorem Law.avg_sub (L : Law ι) (f g : ι → ℝ) :
    L.avg (fun i => f i - g i) = L.avg f - L.avg g := by
  simp only [Law.avg, mul_sub, Finset.sum_sub_distrib]

theorem Law.avg_smul (L : Law ι) (c : ℝ) (f : ι → ℝ) :
    L.avg (fun i => c * f i) = c * L.avg f := by
  simp only [Law.avg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Law.avg_nonneg (L : Law ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ L.avg f := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (L.nonneg i) (hf i)

theorem Law.avg_mono (L : Law ι) (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) :
    L.avg f ≤ L.avg g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (L.nonneg i)

theorem Law.exists_pos (L : Law ι) : ∃ i, 0 < L.weight i := by
  by_contra! h
  have hz : ∀ i, L.weight i = 0 := fun i => le_antisymm (h i) (L.nonneg i)
  have ht := L.total
  simp [hz] at ht

theorem Law.zero_on_support (L : Law ι) (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (h : L.avg f = 0) (i : ι) (hi : 0 < L.weight i) :
    f i = 0 := by
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (L.nonneg j) (hn j))).mp h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hx).resolve_left hi.ne'

theorem Law.avg_congr_support (L : Law ι) (f g : ι → ℝ)
    (h : ∀ i, 0 < L.weight i → f i = g i) : L.avg f = L.avg g := by
  unfold Law.avg
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < L.weight i
  · rw [h i hi]
  · have hz : L.weight i = 0 := le_antisymm (le_of_not_gt hi) (L.nonneg i)
    simp [hz]

theorem Law.variance_identity (L : Law ι) (f : ι → ℝ) (m : ℝ) :
    L.avg (fun i => (f i - m)^2) =
      L.avg (fun i => (f i)^2) - 2*m*L.avg f + m^2 := by
  have hp : (fun i => (f i-m)^2) = fun i => f i^2 - (2*m)*f i + m^2 := by
    funext i; ring
  rw [hp, L.avg_add, L.avg_sub, L.avg_smul, L.avg_const]

theorem Law.variance_zero_on_support (L : Law ι) (f : ι → ℝ) (m : ℝ)
    (h1 : L.avg f = m) (h2 : L.avg (fun i => f i^2) = m^2)
    (i : ι) (hi : 0 < L.weight i) : f i = m := by
  have h : L.avg (fun i => (f i-m)^2) = 0 := by
    rw [L.variance_identity, h1, h2]; ring
  have hz := L.zero_on_support (fun i => (f i-m)^2) (fun i => sq_nonneg _) h i hi
  nlinarith

theorem Law.second_ge_mean_sq (L : Law ι) (f : ι → ℝ) :
    (L.avg f)^2 ≤ L.avg (fun i => f i^2) := by
  have h := L.avg_nonneg (fun i => (f i-L.avg f)^2) (fun i => sq_nonneg _)
  rw [L.variance_identity] at h
  nlinarith

theorem Law.cos_mean_bounds (L : Law ι) (x : ι → ℝ) :
    -1 ≤ L.avg (fun i => Real.cos (x i)) ∧ L.avg (fun i => Real.cos (x i)) ≤ 1 := by
  constructor
  · rw [← L.avg_const (-1)]
    exact L.avg_mono _ _ (fun i => Real.neg_one_le_cos _)
  · rw [← L.avg_const 1]
    exact L.avg_mono _ _ (fun i => Real.cos_le_one _)

-- The robust factors' target moments and the two types of forced time.
theorem repeated_edge_forces_clock (L : Law ι) (time : ι → ℝ)
    (h : L.avg (fun i => (Real.cos (2*time i))^2) = 0)
    (i : ι) (hi : 0 < L.weight i) : Real.cos (4*time i) = -1 := by
  have hz := L.zero_on_support (fun i => (Real.cos (2*time i))^2)
    (fun i => sq_nonneg _) h i hi
  have he : 4*time i = 2*(2*time i) := by ring
  rw [he, Real.cos_two_mul]
  nlinarith

theorem repeated_triangle_forces_clock (L : Law ι) (time : ι → ℝ)
    (h1 : L.avg (fun i => Real.cos (3*time i)) = -1/2)
    (h2 : L.avg (fun i => (Real.cos (3*time i))^2) = 1/4)
    (i : ι) (hi : 0 < L.weight i) :
    Real.cos (3*time i) = -1/2 := by
  apply L.variance_zero_on_support _ _ h1 _ i hi
  convert h2 using 1 <;> norm_num

theorem repeated_path_impossible (L : Law ι) (time : ι → ℝ)
    (hs : L.avg (fun i => (Real.cos (Real.sqrt 2*time i))^2) = 1/3)
    (hm : L.avg (fun i => Real.cos (Real.sqrt 2*time i)*Real.cos (Real.sqrt 2*time i)) = 0) :
    False := by
  have h : (fun i => Real.cos (Real.sqrt 2*time i)*Real.cos (Real.sqrt 2*time i)) =
    (fun i => (Real.cos (Real.sqrt 2*time i))^2) := by funext i; ring
  rw [h, hs] at hm
  norm_num at hm

theorem forced_complete_four (L : Law ι) (x : ι → ℝ)
    (h : L.avg (fun i => Real.cos (x i)) = -1)
    (i : ι) (hi : 0 < L.weight i) : Real.cos (x i) = -1 := by
  have hn : ∀ i, 0 ≤ Real.cos (x i) + 1 := fun i => by linarith [Real.neg_one_le_cos (x i)]
  have ha : L.avg (fun i => Real.cos (x i) + 1) = 0 := by
    rw [L.avg_add, L.avg_const, h]; norm_num
  have he := L.zero_on_support _ hn ha i hi
  linarith

theorem claw_forces_clock (L : Law ι) (x : ι → ℝ)
    (h1 : L.avg (fun i => Real.cos (x i)) = -1/2)
    (h2 : L.avg (fun i => (Real.cos (x i))^2) = 1/4)
    (i : ι) (hi : 0 < L.weight i) : Real.cos (x i) = -1/2 := by
  apply L.variance_zero_on_support _ _ h1 _ i hi
  convert h2 using 1 <;> norm_num

end
end ProductResonance

#print axioms ProductResonance.Law.variance_zero_on_support
#print axioms ProductResonance.Law.second_ge_mean_sq
#print axioms ProductResonance.repeated_edge_forces_clock
#print axioms ProductResonance.repeated_triangle_forces_clock
#print axioms ProductResonance.repeated_path_impossible
#print axioms ProductResonance.forced_complete_four
#print axioms ProductResonance.claw_forces_clock


