import WheelAllBasePunctured

noncomputable section
open scoped BigOperators
open Finset MeasureTheory Filter
namespace WheelBorelClassification

def borelUAM (n : ℕ) [NeZero n] (B : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ t ∂μ, B < t) ∧
    ∀ i j : WheelSpectrum.V n,
      (∫ t, Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) t i j) ∂μ) =
        1/(n+1:ℝ)

theorem finite_to_borel {n : ℕ} [NeZero n] {B : ℝ}
    (h : WheelOddFamilies.lateLaw n B) : borelUAM n B := by
  classical
  obtain ⟨J,hJ,t,w,_,_,ht,hw,hm,hu⟩:=h
  let _ : Fintype J := hJ
  let ν : J→Measure ℝ := fun k=>ENNReal.ofReal (w k) • Measure.dirac (t k)
  let μ : Measure ℝ := ∑ k,ν k
  have hprob : IsProbabilityMeasure μ := by
    constructor
    change (∑ k,ν k) Set.univ=1
    rw [sum_apply Finset.univ ν (Set.univ : Set ℝ)]
    simp only [ν,smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _=>(hw k).le),hm,ENNReal.ofReal_one]
  refine ⟨μ,hprob,?_,?_⟩
  · change ∀ᵐ x ∂(∑ k,ν k),B<x
    rw [ae_finsetSum_measure_iff]
    intro k _
    exact Measure.ae_smul_measure (by simpa using ht k) _
  · intro i j
    let f : ℝ→ℝ := fun x=>Complex.normSq (CyclePilotMatrix.evolution
      (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) x i j)
    have hint (k:J) : Integrable f (ν k) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    change (∫ x,f x ∂(∑ k,ν k))=1/(n+1:ℝ)
    rw [integral_finsetSum_measure (fun k _=>hint k)]
    simp only [ν,integral_smul_measure,ENNReal.toReal_ofReal (hw _).le,integral_dirac]
    exact hu i j

/-- Complete classification of arbitrary Borel random-time laws, even
when the law is required to be supported strictly after any given time. -/
theorem borel_iff {n : ℕ} [NeZero n] (hn : 3≤n) (B:ℝ) (hB:0≤B) :
    borelUAM n B ↔ n≠4 := by
  constructor
  · intro h he
    subst n
    obtain ⟨μ,hμ,_,hu⟩:=h
    let _ : IsProbabilityMeasure μ := hμ
    obtain ⟨i,j,hgap⟩:=WheelObstruction.wheel4_borel_gap μ
    rw [hu i j] at hgap
    norm_num at hgap
  · intro h
    exact finite_to_borel (WheelAllBasePunctured.all_positive hn h B hB)

#print axioms finite_to_borel
#print axioms borel_iff
end WheelBorelClassification
