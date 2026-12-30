import WheelHaar

noncomputable section
namespace WheelCertificate
open Finset Set MeasureTheory WheelPhaseLaw WheelMeasureLaw WheelOddLaw WheelHaar
open scoped ENNReal
variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false in
/-- An explicit finite legal phase certificate plus a strictly positive
reference-law remainder gives actual exact uniform mixing. Uses the
automatically bounded floor(n/2)+1 support, not the number of atoms. -/
theorem finite_certificate {J : Type} [Fintype J] (hn : 3≤n)
    (B : ℝ) (hB : 0≤B) (z : J→ClockPhase n) (w : J→ℝ) (r : ℝ)
    (hw : ∀ j,0≤w j) (hr : 0<r) (hm : r+∑ j,w j=1)
    (hz : r • (∫ x,readout x ∂reference) + ∑ j,w j • readout (z j)=0) :
    ∃ (K : Type) (_ : Fintype K) (t p : K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<p k) ∧ (∑ k,p k=1) ∧
      ∀ i j : WheelSpectrum.V n, (∑ k,p k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ)
        (t k) i j))=1/(n+1:ℝ) := by
  classical
  let ν : J→Measure (ClockPhase n) := fun j=>ENNReal.ofReal (w j) • Measure.dirac (z j)
  let ρ : Measure (ClockPhase n) := ENNReal.ofReal r • reference
  let μ := ρ+∑ j,ν j
  have hμ : IsProbabilityMeasure μ := by
    constructor
    change (ρ+∑ j,ν j) univ=1
    rw [add_apply,sum_apply Finset.univ ν (Set.univ : Set (ClockPhase n))]
    simp [ρ,ν,← ENNReal.ofReal_sum_of_nonneg (fun j _=>hw j),
      ← ENNReal.ofReal_add hr.le (sum_nonneg fun j _=>hw j),hm]
  let : IsProbabilityMeasure μ := hμ
  have hρ : ρ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul reference (ENNReal.ofReal_ne_zero_iff.mpr hr)
  let : ρ.IsOpenPosMeasure := hρ
  have hle : ρ≤μ := Measure.le_add_right le_rfl
  let : μ.IsOpenPosMeasure := hle.isOpenPosMeasure
  apply WheelLagRank.bounded_wheel_law hn B hB μ
  have hI (j:J) : Integrable readout (ν j) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hIr : Integrable readout ρ :=
    (readout_integrable reference).smul_measure ENNReal.ofReal_ne_top
  change (∫ x,readout x ∂(ρ+∑ j,ν j))=0
  rw [integral_add_measure hIr (integrable_finsetSum_measure.mpr (fun j _=>hI j)),
    integral_finsetSum_measure (fun j _=>hI j)]
  simp only [ρ,ν,integral_smul_measure,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (hw _),integral_dirac]
  exact hz

#print axioms finite_certificate
end WheelCertificate

