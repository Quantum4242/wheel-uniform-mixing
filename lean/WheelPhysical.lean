import WheelSpectrum
import WheelFourier

noncomputable section
open scoped BigOperators
namespace WheelPhysical
open Finset CyclePilotFourier WheelSpectrum
variable {n : ℕ} [NeZero n]

def rimPhase (q : ℂ) (t : ℝ) (k : ZMod n) : ℂ :=
  if k=0 then ((q+1)*phase t (1+q)+(q-1)*phase t (1-q))/(2*q)
  else phase t (eigenvalue k)

theorem rim_rim (hn:3≤n) (q:ℂ) (hq:q≠0) (h2:q^2=(n:ℂ)+1)
    (t:ℝ) (i j:ZMod n) :
    CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t (.inr i) (.inr j) =
      WheelFourier.amp (rimPhase q t) (i-j) := by
  rw [readout hn q hq h2, B_blocks, BI_blocks, Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂,Matrix.of_apply, D, Fintype.sum_unique,
    one_mul]
  unfold WheelFourier.amp
  rw [mul_sum]
  have hh : ((q+1)/(2*q))*(n:ℂ)⁻¹ * phase t (1+q) =
      ∑ k : ZMod n, if k=0 then ((q+1)/(2*q))*(n:ℂ)⁻¹*phase t (1+q) else 0 := by
    simp
  rw [show Complex.exp (Complex.I * (t:ℂ) * (1+q))*(((q+1)/(2*q))*(n:ℂ)⁻¹) =
      ((q+1)/(2*q))*(n:ℂ)⁻¹*phase t (1+q) by unfold phase; ring,
      hh, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Matrix.diagonal_mul, F, G, rimPhase]
  by_cases hk : k=0
  · subst k
    simp [phase]
    ring
  · simp [hk,phase]
    have hchar : χ ((i-j)*k) = χ (i*k)*χ (-(k*j)) := by
      rw [← ZMod.stdAddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hchar]
    ring

lemma unit_phase (t r : ℝ) : Complex.normSq (phase t (r:ℂ)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

lemma phase_cross (t a b : ℝ) :
    ((phase t (a:ℂ)) * starRingEnd ℂ (phase t (b:ℂ))).re = Real.cos (t*(a-b)) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [show Complex.I * (t:ℂ) * (a:ℂ) + -Complex.I * (t:ℂ) * (b:ℂ) =
    ((t*(a-b):ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

lemma quotient_difference_norm (t q : ℝ) :
    Complex.normSq (phase t (1+(q:ℂ))-phase t (1-(q:ℂ))) =
      4*Real.sin (t*q)^2 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.normSq_sub,
    unit_phase,unit_phase,phase_cross]
  rw [show t*((1+q)-(1-q))=2*(t*q) by ring, Real.cos_two_mul_eq_one_sub]
  ring

theorem hub_probability (hn:3≤n) (q:ℝ) (hq : q≠0)
    (h2 : q^2=(n:ℝ)+1) (t:ℝ) (i : ZMod n) :
    Complex.normSq (CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t (.inr i) (.inl ())) =
      Real.sin (t*q)^2/(n+1:ℝ) := by
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  have h2c : (q:ℂ)^2=(n:ℂ)+1 := by exact_mod_cast h2
  rw [rim_hub hn (q:ℂ) hqc h2c,Complex.normSq_div,quotient_difference_norm]
  rw [Complex.normSq_mul]
  norm_num [Complex.normSq_apply]
  rw [← pow_two,h2]
  have hnpos : (0:ℝ)<(n:ℝ)+1 := by positivity
  field_simp

theorem clock_forces {K : Type*} [Fintype K] (hn:3≤n) (q:ℝ) (hq : q≠0)
    (h2 : q^2=(n:ℝ)+1) (t w:K→ℝ) (hw:∀ k,0≤w k) (hw1:∑ k,w k=1)
    (i:ZMod n)
    (hm : ∑ k,w k * Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (V n) (V n) ℂ) (t k) (.inr i) (.inl ())) = 1/(n+1:ℝ))
    (k:K) (hk:0<w k) : Real.sin (t k*q)^2=1 := by
  have hnpos : 0 < (n+1:ℝ) := by positivity
  have hle (a:K) : Real.sin (t a*q)^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (t a*q),sq_nonneg (Real.cos (t a*q))]
  simp_rw [hub_probability hn q hq h2, ← mul_div_assoc, ← sum_div] at hm
  have hs := (div_left_inj₀ (ne_of_gt hnpos)).mp hm
  have hz : ∑ a,w a*(1-Real.sin (t a*q)^2) = 0 := by
    simp [mul_sub,sum_sub_distrib,hw1,hs]
  have hnon (a:K) (_:a∈univ) : 0≤w a*(1-Real.sin (t a*q)^2) :=
    mul_nonneg (hw a) (sub_nonneg.mpr (hle a))
  have he := (sum_eq_zero_iff_of_nonneg hnon).mp hz k (mem_univ k)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt hk))).symm

lemma antipodal_phase (t q:ℝ) (hc:Real.sin (t*q)^2=1) :
    phase t (1+(q:ℂ)) = -phase t (1-(q:ℂ)) := by
  have hz : Complex.normSq (phase t (1+(q:ℂ))+phase t (1-(q:ℂ)))=0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_sub,Complex.normSq_add,
      unit_phase,unit_phase,phase_cross]
    rw [show t*((1+q)-(1-q))=2*(t*q) by ring,Real.cos_two_mul_eq_one_sub,hc]
    norm_num
  exact eq_neg_of_add_eq_zero_left (Complex.normSq_eq_zero.mp hz)

theorem hub_return_at_clock (hn:3≤n) (q:ℝ) (hq:q≠0) (h2:q^2=(n:ℝ)+1)
    (t:ℝ) (hc:Real.sin (t*q)^2=1) :
    Complex.normSq (CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t (.inl ()) (.inl ())) =
      1/(n+1:ℝ) := by
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  have h2c : (q:ℂ)^2=(n:ℂ)+1 := by exact_mod_cast h2
  rw [hub_hub hn (q:ℂ) hqc h2c,antipodal_phase t q hc]
  have he : (((q:ℂ)-1)*(-phase t (1-(q:ℂ)))+((q:ℂ)+1)*phase t (1-(q:ℂ)))/(2*(q:ℂ)) =
      phase t (1-(q:ℂ))/(q:ℂ) := by field_simp; ring
  rw [he,Complex.normSq_div,← Complex.ofReal_one,← Complex.ofReal_sub,unit_phase]
  simp [Complex.normSq_apply,← pow_two,h2]

theorem wheel_uam_of_lag {K:Type*} [Fintype K] (hn:3≤n) (q:ℝ) (hq:q≠0)
    (h2:q^2=(n:ℝ)+1) (t w:K→ℝ) (hw1:∑ k,w k=1)
    (hclock:∀ k,Real.sin (t k*q)^2=1)
    (hcorr:∀ d : ZMod n, ∑ k,(w k:ℂ)*WheelFourier.corr (rimPhase (q:ℂ) (t k)) d =
      if d=0 then (n:ℂ)^2/(n+1) else 0) :
    ∀ i j:V n, (∑ k,w k * Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (V n) (V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  have h2c : (q:ℂ)^2=(n:ℂ)+1 := by exact_mod_cast h2
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · cases i; cases j
    have hm (k : K) := hub_return_at_clock hn q hq h2 (t k) (hclock k)
    simp_rw [hm]
    rw [← sum_mul,hw1,one_mul]
  · cases i
    simp_rw [hub_rim hn (q:ℂ) hqc h2c, ← rim_hub hn (q:ℂ) hqc h2c _ j,
      hub_probability hn q hq h2,hclock,one_div]
    rw [← sum_mul,hw1,one_mul]
  · cases j
    simp_rw [hub_probability hn q hq h2,hclock,one_div]
    rw [← sum_mul,hw1,one_mul]
  · simp_rw [rim_rim hn (q:ℂ) hqc h2c]
    exact WheelFourier.average_of_corr _ w hcorr (i-j)

theorem rimPhase_norm_at_clock (q:ℝ) (hq:q≠0) (h2:q^2=(n:ℝ)+1)
    (t:ℝ) (hc:Real.sin (t*q)^2=1) (k:ZMod n) :
    Complex.normSq (rimPhase (q:ℂ) t k) =
      if k=0 then 1/(n+1:ℝ) else 1 := by
  unfold rimPhase
  by_cases hk:k=0
  · rw [ite_eq_left hk,ite_eq_left hk,antipodal_phase t q hc]
    have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq
    have he : (((q:ℂ)+1)*(-phase t (1-(q:ℂ)))+((q:ℂ)-1)*phase t (1-(q:ℂ)))/(2*(q:ℂ)) =
        -phase t (1-(q:ℂ))/(q:ℂ) := by field_simp; ring
    rw [he,Complex.normSq_div,Complex.normSq_neg,← Complex.ofReal_one,← Complex.ofReal_sub,unit_phase]
    simp [Complex.normSq_apply,← pow_two,h2]
  · rw [ite_eq_right hk,ite_eq_right hk,CyclePilotCorrelation.eigenvalue_real]
    exact unit_phase _ _

theorem corr_zero_at_clock (q:ℝ) (hq:q≠0) (h2:q^2=(n:ℝ)+1)
    (t:ℝ) (hc:Real.sin (t*q)^2=1) :
    WheelFourier.corr (rimPhase (n:=n) (q:ℂ) t) 0 = (n:ℂ)^2/(n+1) := by
  rw [WheelFourier.corr_zero]
  simp_rw [rimPhase_norm_at_clock q hq h2 t hc]
  have he (j:ZMod n) : Complex.ofReal (if j=0 then 1/(n+1:ℝ) else 1) =
      1 + (if j=0 then (1/(n+1:ℂ)-1) else 0) := by
    by_cases hj:j=0 <;> simp [hj] <;> ring
  have heq : (∑ j : ZMod n, Complex.ofReal (if j=0 then 1/(n+1:ℝ) else 1)) =
      ∑ j : ZMod n, (1 + (if j=0 then (1/(n+1:ℂ)-1) else 0)) := sum_congr rfl (fun j _=>he j)
  rw [heq,sum_add_distrib]
  simp [ZMod.card]
  have hnpos : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hnc : (n:ℂ)+1≠0 := by exact_mod_cast ne_of_gt hnpos
  field_simp
  ring

theorem wheel_uam_from_nonzero_lags {K:Type*} [Fintype K] (hn:3≤n)
    (t w:K→ℝ) (hw1:∑ k,w k=1)
    (hc:∀ k,Real.sin (t k*Real.sqrt (n+1))^2=1)
    (hm:∀ d : ZMod n,d≠0 → ∑ k,(w k:ℂ)*WheelFourier.corr
      (rimPhase ((Real.sqrt (n+1):ℝ):ℂ) (t k)) d=0) :
    ∀ i j:V n, (∑ k,w k * Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (V n) (V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  have hn1 : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hq : Real.sqrt (n+1:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn1)
  have h2 : Real.sqrt (n+1:ℝ)^2=(n:ℝ)+1 := Real.sq_sqrt hn1.le
  refine wheel_uam_of_lag hn _ hq h2 t w hw1 hc ?_
  intro d
  by_cases hd:d=0
  · subst d
    simp_rw [corr_zero_at_clock _ hq h2 _ (hc _)]
    have hwc : ∑ k,(w k:ℂ)=1 := by exact_mod_cast hw1
    rw [← sum_mul,hwc,one_mul,ite_true]
  · rw [ite_eq_right hd]
    exact hm d hd

/-- Exact finite-law equivalence: actual graph-wide mixing iff every
positive-weight time lies on the hub clock and the nonconstant Fourier
lags vanish in the common law. -/
theorem wheel_finite_iff {K:Type*} [Fintype K] (hn:3≤n)
    (t w:K→ℝ) (hw:∀ k,0<w k) (hw1:∑ k,w k=1) :
    (∀ i j:V n, (∑ k,w k * Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (V n) (V n) ℂ) (t k) i j))=1/(n+1:ℝ)) ↔
    (∀ k,Real.sin (t k*Real.sqrt (n+1))^2=1) ∧
    (∀ d : ZMod n,d≠0 → ∑ k,(w k:ℂ)*WheelFourier.corr
      (rimPhase ((Real.sqrt (n+1):ℝ):ℂ) (t k)) d=0) := by
  have hn1 : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hq : Real.sqrt (n+1:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn1)
  have h2 : Real.sqrt (n+1:ℝ)^2=(n:ℝ)+1 := Real.sq_sqrt hn1.le
  have hqc : ((Real.sqrt (n+1:ℝ)):ℂ)≠0 := by exact_mod_cast hq
  have h2c : ((Real.sqrt (n+1:ℝ)):ℂ)^2=(n:ℂ)+1 := by exact_mod_cast h2
  constructor
  · intro h
    refine ⟨fun k=>clock_forces hn _ hq h2 t w (fun a=>(hw a).le) hw1
      (0:ZMod n) (h (.inr 0) (.inl ())) k (hw k),?_⟩
    have hread (x : ZMod n) : ∑ a,w a*Complex.normSq
        (WheelFourier.amp (rimPhase ((Real.sqrt (n+1:ℝ)):ℂ) (t a)) x)=1/(n+1:ℝ) := by
      simpa only [rim_rim hn _ hqc h2c,sub_zero] using h (.inr x) (.inr 0)
    intro d hd
    simpa [hd] using WheelFourier.corr_of_average _ w hread d
  · rintro ⟨hc,hm⟩
    exact wheel_uam_from_nonzero_lags hn t w hw1 hc hm

#print axioms wheel_finite_iff
#print axioms rimPhase_norm_at_clock
#print axioms corr_zero_at_clock
#print axioms wheel_uam_from_nonzero_lags
#print axioms wheel_uam_of_lag
#print axioms hub_return_at_clock
#print axioms hub_probability
#print axioms clock_forces
#print axioms rim_rim
end WheelPhysical

