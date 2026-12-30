import WheelMeasureLaw
import WheelOddMoments
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace WheelOddLaw
open Set MeasureTheory WheelPhaseLaw WheelMeasureLaw CyclePilotPhaseCriterion
variable {n : ℕ} [NeZero n]

instance : BorelSpace (ClockPhase n) := ⟨rfl⟩

instance : CompactSpace (ClockPhase n) := by
  change CompactSpace ↑({z : I n → Circle | legal frequencies z ∧ z (.inl ()) ∈ clockSet})
  apply isCompact_iff_compactSpace.mp
  exact ((CyclePilotApproxCriterion.relationSpace_closed (frequencies (n:=n))).inter
    (clock_closed.preimage (continuous_apply (.inl ())))).isCompact

def moments (μ : Measure (ClockPhase n)) (i j : ZMod n) : ℂ :=
  ∫ z, coefficients z.val i * starRingEnd ℂ (coefficients z.val j) ∂μ

theorem pair_integrable (μ : Measure (ClockPhase n)) [IsProbabilityMeasure μ]
    (i j : ZMod n) :
    Integrable (fun z : ClockPhase n=>coefficients z.val i*starRingEnd ℂ (coefficients z.val j)) μ :=
  ((coefficients_continuous i).comp continuous_subtype_val |>.mul
    (Complex.continuous_conj.comp ((coefficients_continuous j).comp continuous_subtype_val))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem readout_integrable (μ : Measure (ClockPhase n)) [IsProbabilityMeasure μ] :
    Integrable readout μ :=
  readout_continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

set_option backward.isDefEq.respectTransparency false in
/-- The three concrete second-moment prescriptions of the odd-wheel
construction suffice for actual finite UAM. The law is over legal
clock phases, not over approximate times. -/
theorem odd_law (hodd : Odd n) (hn : 3<n) (B : ℝ) (hB : 0≤B)
    (μ : Measure (ClockPhase n)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hzero₁ : ∀ j, j≠0 → moments μ 0 j=0)
    (hzero₂ : ∀ j, j≠0 → moments μ j 0=0)
    (href : ∀ j, j≠0 → moments μ (-j) j=1)
    (hother : ∀ i j, i≠0 → j≠0 → i≠j → i≠-j →
      moments μ i j= -(1/((n:ℂ)-3))) :
    ∃ (K : Type) (_ : Fintype K) (t w : K → ℝ),
      Fintype.card K ≤ Module.finrank ℝ (Submodule.span ℝ (range (readout (n:=n)))) + 1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧
      (∑ k,w k=1) ∧ ∀ i j : WheelSpectrum.V n,
      (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ)
        (t k) i j))=1/(n+1:ℝ) := by
  have hI := readout_integrable μ
  apply exact_from_full_support (Nat.le_of_lt hn) B hB μ hI
  funext d
  let proj : Lags n →L[ℝ] ℂ := ContinuousLinearMap.proj d
  change proj (∫ z,readout z ∂μ)=0
  rw [← proj.integral_comp_comm hI]
  change (∫ z,∑ j,coefficients z.val (j+d.val) * starRingEnd ℂ (coefficients z.val j) ∂μ)=0
  rw [integral_finsetSum _ (fun j _=>pair_integrable μ _ _)]
  exact WheelOddMoments.odd_punctured_moment hodd hn _ hzero₁ hzero₂ href hother d.val d.property

#print axioms odd_law
end WheelOddLaw

