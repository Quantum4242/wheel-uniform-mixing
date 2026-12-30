import WheelPhaseLaw
import WheelFullSupport

noncomputable section
namespace WheelMeasureLaw
open Set MeasureTheory WheelPhaseLaw CyclePilotPhaseCriterion
open scoped BigOperators
variable {n : ℕ} [NeZero n]

abbrev ClockPhase (n : ℕ) [NeZero n] :=
  {z : I n → Circle // legal frequencies z ∧ z (.inl ()) ∈ clockSet}

instance : MeasurableSpace (ClockPhase n) := borel _

def readout (z : ClockPhase n) : Lags n := lags z.val

theorem readout_continuous : Continuous (readout (n:=n)) :=
  lags_continuous.comp continuous_subtype_val

set_option backward.isDefEq.respectTransparency false in
/-- A full-support probability law on the LEGAL clock phase space with
zero mean nonconstant lags gives a finite exact physical UAM law, even
arbitrarily late. The relative dimension is selected automatically. -/
theorem exact_from_full_support (hn : 3≤n) (B : ℝ) (hB : 0≤B)
    (μ : Measure (ClockPhase n)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hi : Integrable readout μ) (hz : ∫ z,readout z ∂μ=0) :
    ∃ (K : Type) (_ : Fintype K) (t w : K → ℝ),
      Fintype.card K ≤ Module.finrank ℝ (Submodule.span ℝ (range (readout (n:=n)))) + 1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧
      (∑ k,w k=1) ∧ ∀ i j : WheelSpectrum.V n,
      (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ)
        (t k) i j))=1/(n+1:ℝ) := by
  classical
  let S := Submodule.span ℝ (range (readout (n:=n)))
  obtain ⟨W,hW⟩ := S.exists_isCompl
  let P : Lags n →L[ℝ] S := (S.projectionOnto W hW).toContinuousLinearMap
  have hfix (z : ClockPhase n) : (P (readout z):Lags n)=readout z := by
    have h : readout z ∈ S := Submodule.subset_span (mem_range_self z)
    exact congrArg (fun v : S => (v:Lags n)) (S.projectionOnto_apply_left hW ⟨_,h⟩)
  let f : ClockPhase n → S := P ∘ readout
  have hspan : Submodule.span ℝ (range f)=⊤ := by
    apply Submodule.map_injective_of_injective S.injective_subtype
    rw [Submodule.map_span,Submodule.map_subtype_top]
    have he : S.subtype '' range f = range (readout (n:=n)) := by
      ext y
      constructor
      · rintro ⟨_,⟨z,rfl⟩,rfl⟩
        exact ⟨z,(hfix z).symm⟩
      · rintro ⟨z,rfl⟩
        exact ⟨f z,mem_range_self z,hfix z⟩
    rw [he]
  have hfi : Integrable f μ := P.integrable_comp hi
  have hfz : ∫ z,f z ∂μ=0 := by
    change (∫ z,P (readout z) ∂μ)=0
    rw [P.integral_comp_comm hi,hz,map_zero]
  have hI := WheelFullSupport.full_support_interior μ f
    (P.continuous.comp readout_continuous) hfi hfz hspan
  have hr : range f = (P ∘ lags) '' {z | legal frequencies z ∧ z (.inl ()) ∈ clockSet} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  rw [hr] at hI
  exact wheel_law_from_strict_certificate hn B hB S P
    (fun z hl hc=>hfix ⟨z,hl,hc⟩) hI

#print axioms exact_from_full_support
end WheelMeasureLaw

