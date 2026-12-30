import BorelReduction
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace WheelFullSupport
open Set Filter MeasureTheory CenteredFaceCore
variable {T E : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [OpensMeasurableSpace T] in
/-- Full support and zero barycenter eliminate all supporting hyperplanes
in the linear span of the readout. No claim that a closed convex hull
equals the actual convex hull is used. -/
theorem full_support_interior (μ : Measure T) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (F : T → E) (hF : Continuous F)
    (hi : Integrable F μ) (hzero : ∫ x,F x ∂μ=0)
    (hspan : Submodule.span ℝ (range F)=⊤) :
    (0:E) ∈ interior (closure (convexHull ℝ (range F))) := by
  have hm : (0:E)∈convexHull ℝ (range F) :=
    BorelReduction.zero_integral_mem_convexHull μ F hi hzero _
      (Eventually.of_forall fun x=>mem_range_self x)
  let C := closure (convexHull ℝ (range F))
  by_contra hno
  obtain ⟨f,hf,hneg⟩ := support_at_zero C (convex_convexHull ℝ _).closure
    (subset_closure hm) hno
  have hnon (x:T) : 0 ≤ -f (F x) :=
    neg_nonneg.mpr (hneg _ (subset_closure (subset_convexHull ℝ _ (mem_range_self x))))
  have hint : Integrable (fun x=>-f (F x)) μ := (f.integrable_comp hi).neg
  have hz : (∫ x,-f (F x) ∂μ)=0 := by
    rw [integral_neg,f.integral_comp_comm hi,hzero,map_zero,neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg hnon hint).mp hz
  have heq : (fun x=>-f (F x)) = (0:T→ℝ) :=
    (f.continuous.comp hF).neg.ae_eq_iff_eq μ continuous_zero |>.mp hae
  have hk : Submodule.span ℝ (range F) ≤ LinearMap.ker f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact neg_eq_zero.mp (congrFun heq x)
  rw [hspan] at hk
  apply hf
  ext x
  exact hk (Submodule.mem_top : x ∈ (⊤:Submodule ℝ E))

#print axioms full_support_interior
end WheelFullSupport

