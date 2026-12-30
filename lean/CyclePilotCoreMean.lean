import CyclePilotCoreReciprocalBound

namespace CyclePilotCoreEnvelope

def exceptionMean (p ρ e E : ℚ) : ℚ := (ρ*p-e*E)/(p-e-E+ρ)

theorem meanInterval (p ρ e E : ℚ) (he : e≤ρ) (hE : ρ≤E) (hp : E<p) :
    e≤exceptionMean p ρ e E ∧ exceptionMean p ρ e E≤E := by
  have hd : 0<p-e-E+ρ := by linarith
  have h1 := mul_nonneg (sub_nonneg.mpr he) (show 0≤p-e by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hE) (show 0≤p-E by linarith)
  unfold exceptionMean
  constructor
  · apply (le_div_iff₀ hd).2; nlinarith only [h1]
  · apply (div_le_iff₀ hd).2; nlinarith only [h2]

theorem meanVarianceIdentity (p ρ e E : ℚ) (he : e≤ρ) (hE : ρ≤E) (hp : E<p) :
    let μ := exceptionMean p ρ e E
    μ-ρ = (μ-e)*(E-μ)/(p-μ) := by
  dsimp
  have hd : 0<p-e-E+ρ := by linarith
  have hm := (meanInterval p ρ e E he hE hp).2
  have hh : 0<p-exceptionMean p ρ e E := by linarith
  apply (eq_div_iff hh.ne').2
  have hdef : exceptionMean p ρ e E*(p-e-E+ρ)=ρ*p-e*E := by
    unfold exceptionMean; field_simp
  nlinarith only [hdef]

theorem meanBound (p p₀ ρ e E : ℚ) (he : e≤ρ) (hE : ρ≤E) (hp0 : E<p₀)
    (hp : p₀≤p) (hgap : E=e+2) :
    exceptionMean p ρ e E ≤ ρ+1/(p₀-E) := by
  let μ := exceptionMean p ρ e E
  have hh : E<p := hp0.trans_le hp
  have hm := meanInterval p ρ e E he hE hh
  have hv : (μ-e)*(E-μ)≤1 := by nlinarith [sq_nonneg (μ-e-1)]
  have hd : 0<p₀-E := sub_pos.mpr hp0
  have hdm : p₀-E≤p-μ := by dsimp [μ]; linarith [hm.2]
  have hq := div_le_div₀ (by norm_num : (0:ℚ)≤1) hv hd hdm
  have hid := meanVarianceIdentity p ρ e E he hE hh
  change μ-ρ=(μ-e)*(E-μ)/(p-μ) at hid
  linarith only [hq,hid]

theorem inverseSquareLoss (ρ Δ : ℚ) (hr : 0<ρ) (hΔ : 0≤Δ) :
    1/ρ^2-1/(ρ+Δ)^2 ≤ 2*Δ/ρ^3 := by
  have hrd : 0<ρ+Δ := by linarith
  have he : 2*Δ/ρ^3 - (1/ρ^2-1/(ρ+Δ)^2) =
      Δ^2*(3*ρ+2*Δ)/(ρ^3*(ρ+Δ)^2) := by field_simp; ring
  have hnon : 0≤Δ^2*(3*ρ+2*Δ)/(ρ^3*(ρ+Δ)^2) := by
    exact div_nonneg (mul_nonneg (sq_nonneg Δ) (by linarith)) (mul_nonneg (pow_nonneg hr.le _) (sq_nonneg _))
  linarith only [he,hnon]

#print axioms meanInterval
#print axioms meanVarianceIdentity
#print axioms meanBound
#print axioms inverseSquareLoss
end CyclePilotCoreEnvelope
