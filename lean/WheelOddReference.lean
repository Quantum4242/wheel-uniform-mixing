import WheelCertificate
import CyclePilotOddGapCount

noncomputable section
namespace WheelOddReference
open Finset Set MeasureTheory WheelPhaseLaw WheelMeasureLaw WheelOddLaw WheelHaar
open CyclePilotCorrelation
variable {n : ℕ} [NeZero n]

abbrev r (k : ZMod n) : I n := .inr (.inr k)
abbrev p (n : ℕ) : I n := .inr (.inl ())

theorem lam_bounds (k : ZMod n) : -2≤lam k ∧ lam k≤2 := by
  unfold lam
  rw [CyclePilotFourier.eigenvalue_cos,Complex.ofReal_re]
  constructor
  · linarith [Real.neg_one_le_cos (2*Real.pi*k.val/n)]
  · linarith [Real.cos_le_one (2*Real.pi*k.val/n)]

omit [NeZero n] in
theorem q_large (hn : 9≤n) : 3<q n := by
  have h : (9:ℝ)≤n := by exact_mod_cast hn
  unfold q
  nlinarith [Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity),Real.sqrt_nonneg ((n:ℝ)+1)]

private theorem ref_raw_zero (hn:9≤n) (i j : ZMod n) (hi:i≠0) (hj:j≠0) (hij:i≠j) (hij':i≠-j) :
    moments reference i j=0 := by
  have hne : lam i≠lam j := fun h=>(CyclePilotOddGapCount.lam_eq_iff i j).1 h |>.elim hij hij'
  have hq := q_large hn
  have hp : 0 < |frequencies (r i)-frequencies (r j)| := by
    simp [frequencies,hi,hj,sub_ne_zero.mpr hne]
  have hb : |frequencies (r i)-frequencies (r j)| < 2*q n := by
    simp only [frequencies,ite_eq_right hi,ite_eq_right hj,abs_lt]
    constructor <;> linarith [(lam_bounds i).1,(lam_bounds i).2,(lam_bounds j).1,(lam_bounds j).2]
  simpa [moments,coefficients,hi,hj] using reference_pair_zero (r i) (r j) (pairChar_step_ne _ _ hp hb)

private theorem raw_pair_integrable (i j:I n) :
    Integrable (fun z : ClockPhase n=>(z.val i:ℂ)*starRingEnd ℂ (z.val j)) reference := by
  have h (k:I n) : Continuous (fun z:ClockPhase n=>(z.val k:ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply k).comp continuous_subtype_val)
  exact ((h i).mul (Complex.continuous_conj.comp (h j))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem reference_zero_left (hn:9≤n) (j:ZMod n) (hj:j≠0) :
    moments reference 0 j=0 := by
  have hq := q_large hn
  have h1 : 0 < |frequencies (p n)-frequencies (r j)| := by
    simp only [frequencies,ite_eq_right hj]
    exact abs_pos.mpr (by linarith [(lam_bounds j).2])
  have h2 : |frequencies (p n)-frequencies (r j)| < 2*q n := by
    simp only [frequencies,ite_eq_right hj,abs_lt]
    constructor <;> linarith [(lam_bounds j).1,(lam_bounds j).2]
  have h3 : 0 < |frequencies (r (0:ZMod n))-frequencies (r j)| := by
    simp only [frequencies,ite_true,ite_eq_right hj]
    exact abs_pos.mpr (by linarith [(lam_bounds j).1])
  have h4 : |frequencies (r (0:ZMod n))-frequencies (r j)| < 2*q n := by
    simp only [frequencies,ite_true,ite_eq_right hj,abs_lt]
    constructor <;> linarith [(lam_bounds j).1,(lam_bounds j).2]
  have ha := reference_pair_zero (p n) (r j) (pairChar_step_ne _ _ h1 h2)
  have hb := reference_pair_zero (r (0:ZMod n)) (r j) (pairChar_step_ne _ _ h3 h4)
  let A := ((q n:ℂ)+1)/(2*(q n:ℂ))
  let B := ((q n:ℂ)-1)/(2*(q n:ℂ))
  have he (z:ClockPhase n) : coefficients z.val 0 * starRingEnd ℂ (coefficients z.val j) =
      A*((z.val (p n):ℂ)*starRingEnd ℂ (z.val (r j))) +
      B*((z.val (r 0):ℂ)*starRingEnd ℂ (z.val (r j))) := by
    simp [coefficients,hj,A,B]
    ring
  simp_rw [moments,he]
  rw [integral_add ((raw_pair_integrable (p n) (r j)).const_mul A)
      ((raw_pair_integrable (r 0) (r j)).const_mul B),integral_const_mul,integral_const_mul,ha,hb,mul_zero,mul_zero,add_zero]

theorem reference_zero_right (hn:9≤n) (j:ZMod n) (hj:j≠0) :
    moments reference j 0=0 := by
  have hh := congrArg (starRingEnd ℂ) (reference_zero_left hn j hj)
  unfold moments at hh
  rw [← integral_conj] at hh
  simp only [moments,map_mul,Complex.conj_conj,map_zero,mul_comm] at hh ⊢
  exact hh

theorem reference_reflected (j:ZMod n) (hj:j≠0) : moments reference (-j) j=1 := by
  have he (z:ClockPhase n) : coefficients z.val (-j)*starRingEnd ℂ (coefficients z.val j)=1 := by
    rw [WheelLagRank.coefficients_reflection z.val z.property.1 j]
    simp [coefficients,hj,Complex.mul_conj,Circle.normSq_coe]
  simp_rw [moments,he]
  simp

/-- For all ordinary odd wheels n≥9, the full-support legal-clock
reference law has lag barycenter exactly the constant vector one.
It is the positive side of the odd-wheel negative-margin construction. -/
theorem reference_lags (hodd:Odd n) (hn:9≤n) :
    (∫ z,readout z ∂(reference (n:=n)))=1 := by
  funext d
  let L : Lags n →L[ℝ] ℂ := ContinuousLinearMap.proj d
  change L (∫ z,readout z ∂(reference (n:=n)))=1
  rw [← L.integral_comp_comm (readout_integrable reference)]
  change (∫ z,∑ j,coefficients z.val (j+d.val)*starRingEnd ℂ (coefficients z.val j) ∂reference)=1
  rw [integral_finsetSum _ (fun j _=>pair_integrable reference _ _)]
  have hh := WheelOddMoments.odd_punctured_moment_general hodd 0 (moments reference)
    (reference_zero_left hn) (reference_zero_right hn) reference_reflected (ref_raw_zero hn) d.val d.property
  simpa [moments] using hh

#print axioms reference_zero_left
#print axioms reference_zero_right
#print axioms reference_reflected
#print axioms reference_lags
end WheelOddReference

