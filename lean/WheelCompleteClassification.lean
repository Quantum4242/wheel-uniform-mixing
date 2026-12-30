import WheelBorelClassification
import WheelClockMeasure

noncomputable section
namespace WheelCompleteClassification
open MeasureTheory Filter

/-- The full matrix is uniform for some probability law supported
after the prescribed time exactly when the rim size is not four. -/
theorem classify {n:ℕ} [NeZero n] (hn:3≤n) (B:ℝ) (hB:0≤B) :
    WheelBorelClassification.borelUAM n B ↔ n≠4 :=
  WheelBorelClassification.borel_iff hn B hB

/-- Every law attaining uniformity, without a discrete-law assumption,
is concentrated on the countable half-period clock. -/
theorem forced_clock {n:ℕ} [NeZero n] (hn:3≤n)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hu:∀ i j:WheelSpectrum.V n,
      (∫ t, Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) t i j) ∂μ) =
        1/(n+1:ℝ)) :
    ∀ᵐ t ∂μ,t∈WheelClockMeasure.Clock (Real.sqrt (n+1)) :=
  WheelClockMeasure.physical_measure_clock hn μ 0 (hu (.inr 0) (.inl ()))

theorem no_atomless {n:ℕ} [NeZero n] (hn:3≤n)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ¬ ∀ i j:WheelSpectrum.V n,
      (∫ t, Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) t i j) ∂μ) =
        1/(n+1:ℝ) := by
  intro hu
  exact WheelClockMeasure.no_atomless_wheel_uam hn μ 0 (hu (.inr 0) (.inl ()))

#print axioms classify
#print axioms forced_clock
#print axioms no_atomless
#print axioms WheelClockMeasure.clock_countable
#print axioms WheelObstruction.wheel4_borel_gap
#print axioms WheelAllBasePunctured.all_positive
end WheelCompleteClassification
