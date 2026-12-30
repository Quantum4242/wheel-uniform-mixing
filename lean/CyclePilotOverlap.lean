import CyclePilotCosineAlgebra

/-! Finite square-root overlap bound: classical Hellinger affinity versus
total variation, proved with pointwise elementary inequalities only. -/
noncomputable section
namespace CyclePilotOverlap
open Finset

theorem sqrt_pointwise (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y - |x-y| ≤ 2*Real.sqrt x * Real.sqrt y ∧
      2*Real.sqrt x * Real.sqrt y ≤ x+y := by
  have hx2 := Real.sq_sqrt hx
  have hy2 := Real.sq_sqrt hy
  constructor
  · rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)
      nlinarith
  · nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]

theorem overlap_bounds {α : Type*} (S : Finset α) (p q : α → ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (hpm : ∑ a ∈ S, p a = 1) (hqm : ∑ a ∈ S, q a = 1) :
    1 - (∑ a ∈ S, |p a - q a|) / 2 ≤
      ∑ a ∈ S, Real.sqrt (p a) * Real.sqrt (q a) ∧
    (∑ a ∈ S, Real.sqrt (p a) * Real.sqrt (q a)) ≤ 1 := by
  have hl := sum_le_sum (s := S) (fun a ha => (sqrt_pointwise (p a) (q a) (hp a ha) (hq a ha)).1)
  have hu := sum_le_sum (s := S) (fun a ha => (sqrt_pointwise (p a) (q a) (hp a ha) (hq a ha)).2)
  simp only [mul_assoc, ← mul_sum, sum_sub_distrib, sum_add_distrib, hpm, hqm] at hl hu
  constructor <;> linarith

#print axioms sqrt_pointwise
#print axioms overlap_bounds
end CyclePilotOverlap
