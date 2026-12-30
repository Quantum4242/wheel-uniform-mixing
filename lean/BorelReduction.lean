import CenteredFaceCore
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Projection

/-! Arbitrary integrable probability laws need no additional support
points beyond the finite convex hull. The proof does not assume the
range is closed and uses the previously checked centered face core. -/
noncomputable section
namespace BorelReduction
open Set Finset MeasureTheory Filter CenteredFaceCore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Type*} [MeasurableSpace T]

theorem zero_integral_mem_convexHull (μ : Measure T) [IsProbabilityMeasure μ]
    (f : T→E) (hf : Integrable f μ) (h0 : (∫ x, f x ∂μ)=0)
    (S : Set E) (hS : ∀ᵐ x ∂μ,f x∈S) :
    (0:E)∈convexHull ℝ S := by
  classical
  let P : ℕ→Prop := fun r=>∃ V : Submodule ℝ E,
    (∀ᵐ x ∂μ,f x∈V) ∧ Module.finrank ℝ V=r
  have hex : ∃ r,P r := ⟨Module.finrank ℝ (⊤ : Submodule ℝ E),⊤,
    Eventually.of_forall (fun x=>Submodule.mem_top),rfl⟩
  obtain ⟨V,hV,hr⟩ := Nat.find_spec hex
  obtain ⟨W,hW⟩ := V.exists_isCompl
  let L : E→L[ℝ] V := (V.projectionOnto W hW).toContinuousLinearMap
  have hL (v : V) : L (v:E)=v := V.projectionOnto_apply_left hW v
  let g : T→V := fun x=>L (f x)
  have hg : Integrable g μ := L.integrable_comp hf
  have hg0 : (∫ x,g x ∂μ)=0 := by
    change (∫ x,L (f x) ∂μ)=0
    rw [L.integral_comp_comm hf,h0,map_zero]
  have hgv : ∀ᵐ x ∂μ,(g x:E)=f x := by
    filter_upwards [hV] with x hx
    exact congrArg (fun v : V=>(v:E)) (hL ⟨f x,hx⟩)
  have hgs : ∀ᵐ x ∂μ,g x∈sectionSet S V := by
    filter_upwards [hS,hgv] with x hx he
    change (g x:E)∈S
    rwa [he]
  let C : Set V := closure (convexHull ℝ (sectionSet S V))
  have hc : Convex ℝ C := (convex_convexHull ℝ _).closure
  have hc0 : (0:V)∈C := by
    rw [← hg0]
    exact hc.integral_mem isClosed_closure
      (hgs.mono fun x hx=>subset_closure (subset_convexHull ℝ _ hx)) hg
  by_cases hi : (0:V)∈interior C
  · have hm := interior_closedHull_subset_hull (sectionSet S V) hi
    exact convexHull_mono inter_subset_left ((zero_section_iff S V).mp hm)
  · obtain ⟨ℓ,hℓ,hle⟩ := support_at_zero C hc hc0 hi
    have hnon : 0≤ᵐ[μ] (fun x=>-ℓ (g x)) := by
      filter_upwards [hgs] with x hx
      exact neg_nonneg.mpr (hle _ (subset_closure (subset_convexHull ℝ _ hx)))
    have hi' : Integrable (fun x=>-ℓ (g x)) μ := (ℓ.integrable_comp hg).neg
    have hz : (∫ x,-ℓ (g x) ∂μ)=0 := by rw [integral_neg,ℓ.integral_comp_comm hg,hg0,map_zero,neg_zero]
    have hae : (fun x=>-ℓ (g x)) =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hnon hi').mp hz
    have hcut : ∀ᵐ x ∂μ,f x∈cut V ℓ := by
      filter_upwards [hae,hgv] with x hx he
      exact ⟨g x,neg_eq_zero.mp hx,he⟩
    have hlt := Submodule.finrank_lt_finrank_of_lt (cut_lt V ℓ hℓ)
    rw [hr] at hlt
    exact False.elim (Nat.not_le_of_gt hlt (Nat.find_min' hex ⟨cut V ℓ,hcut,rfl⟩))

/-- A convex law on an arbitrary set of observations is equivalent
to a Borel probability law concentrated on that set. The reverse
construction is a finite mixture of Dirac measures. -/
theorem borel_iff_hull [MeasurableSingletonClass T] (f : T→E) (D : Set T) :
    (∃ μ : Measure T, IsProbabilityMeasure μ ∧ Integrable f μ ∧
      (∀ᵐ t ∂μ,t∈D) ∧ (∫ t,f t ∂μ)=0) ↔
    (0:E)∈convexHull ℝ (f '' D) := by
  classical
  constructor
  · rintro ⟨μ,hprob,hf,hD,h0⟩
    let _ : IsProbabilityMeasure μ := hprob
    exact zero_integral_mem_convexHull μ f hf h0 _ (hD.mono fun t ht=>⟨t,ht,rfl⟩)
  · intro h
    obtain ⟨J,hJ,y,p,hy,_,hp,hm,hs⟩ := eq_pos_convex_span_of_mem_convexHull h
    let _ : Fintype J := hJ
    choose t ht hft using fun j=>hy ⟨j,rfl⟩
    let μj : J→Measure T := fun j=>ENNReal.ofReal (p j) • Measure.dirac (t j)
    let μ : Measure T := ∑ j,μj j
    have hprob : IsProbabilityMeasure μ := by
      constructor
      change (∑ j,μj j) univ=1
      rw [sum_apply Finset.univ μj (Set.univ : Set T)]
      simp only [μj,smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply,smul_eq_mul,mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _=>(hp j).le),hm,ENNReal.ofReal_one]
    have hint (j : J) : Integrable f (μj j) := by
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨μ,hprob,integrable_finsetSum_measure.mpr (fun j _=>hint j),?_,?_⟩
    · change ∀ᵐ x ∂(∑ j,μj j),x∈D
      rw [ae_finsetSum_measure_iff]
      intro j _
      exact Measure.ae_smul_measure (by simpa using ht j) _
    · change (∫ x,f x ∂(∑ j,μj j))=0
      rw [integral_finsetSum_measure (fun j _=>hint j)]
      simp only [μj,integral_smul_measure,ENNReal.toReal_ofReal (hp _).le,integral_dirac,hft]
      exact hs

#print axioms zero_integral_mem_convexHull
#print axioms borel_iff_hull
end BorelReduction

