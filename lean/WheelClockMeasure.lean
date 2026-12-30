import WheelPhysical
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace WheelClockMeasure
open MeasureTheory Set Filter
open scoped Topology

def Clock (q : ℝ) : Set ℝ := {t | Real.sin (t*q)^2=1}

theorem clock_countable (q : ℝ) (hq : q≠0) : (Clock q).Countable := by
  refine (countable_range (fun k : ℤ => ((2*(k:ℝ)+1)*Real.pi/2)/q)).mono ?_
  intro t ht
  have hc : Real.cos (t*q)=0 := by
    change Real.sin (t*q)^2=1 at ht
    nlinarith [Real.sin_sq_add_cos_sq (t*q)]
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp hc
  exact ⟨k,(div_eq_iff hq).mpr hk.symm⟩

/-- Any Borel probability law achieving the relevant hub-to-rim
probability must be concentrated on the exact clock. No atomicity
assumption is made. -/
theorem measure_clock_forces (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q : ℝ) (h : ∫ t,Real.sin (t*q)^2 ∂μ=1) :
    ∀ᵐ t ∂μ,t∈Clock q := by
  have hnon (t : ℝ) : 0≤1-Real.sin (t*q)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq (t*q),sq_nonneg (Real.cos (t*q))]
  have hc : Continuous (fun t:ℝ=>Real.sin (t*q)^2) := by fun_prop
  have hi : Integrable (fun t:ℝ=>Real.sin (t*q)^2) μ :=
    (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; linarith [hnon t])
  have hI : Integrable (fun t:ℝ=>1-Real.sin (t*q)^2) μ :=
    (integrable_const 1).sub hi
  have he : (∫ t,1-Real.sin (t*q)^2 ∂μ)=0 := by
    rw [integral_sub (integrable_const _) hi,h]
    simp
  have hh := (integral_eq_zero_iff_of_nonneg hnon hI).mp he
  filter_upwards [hh] with t ht
  exact (sub_eq_zero.mp ht).symm

theorem physical_measure_clock {n : ℕ} [NeZero n] (hn:3≤n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ZMod n)
    (hm : ∫ t,Complex.normSq (CyclePilotMatrix.evolution
      (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) t
      (.inr i) (.inl ())) ∂μ=1/(n+1:ℝ)) :
    ∀ᵐ t ∂μ,t∈Clock (Real.sqrt (n+1)) := by
  have hpos : 0 < (n+1:ℝ) := by positivity
  have hq : Real.sqrt (n+1:ℝ)≠0 := (Real.sqrt_pos.2 hpos).ne'
  have h2 : Real.sqrt (n+1:ℝ)^2=(n:ℝ)+1 := Real.sq_sqrt hpos.le
  simp_rw [WheelPhysical.hub_probability hn _ hq h2] at hm
  rw [integral_div] at hm
  exact measure_clock_forces μ _ ((div_left_inj₀ hpos.ne').mp hm)

/-- Exact wheel UAM is impossible for every atomless time law,
in particular for every absolutely continuous sampling density. -/
theorem no_atomless_wheel_uam {n : ℕ} [NeZero n] (hn:3≤n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (i : ZMod n) :
    (∫ t,Complex.normSq (CyclePilotMatrix.evolution
      (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) t
      (.inr i) (.inl ())) ∂μ) ≠ 1/(n+1:ℝ) := by
  intro h
  have hq : Real.sqrt (n+1:ℝ)≠0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hnull := (clock_countable _ hq).measure_zero μ
  have hae := physical_measure_clock hn μ i h
  have hnot : ∀ᵐ t ∂μ,t∉Clock (Real.sqrt (n+1:ℝ)) := ae_iff.mpr (by simpa using hnull)
  have hf : ∀ᵐ t ∂μ,False := by filter_upwards [hae,hnot] with t ht hn; exact hn ht
  exact (IsProbabilityMeasure.ne_zero μ) (by simpa using hf)

#print axioms clock_countable
#print axioms measure_clock_forces
#print axioms physical_measure_clock
#print axioms no_atomless_wheel_uam
end WheelClockMeasure

