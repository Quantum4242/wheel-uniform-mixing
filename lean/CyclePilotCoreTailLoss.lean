import CyclePilotCoreMean

namespace CyclePilotCoreEnvelope

/-- The concrete final tail's one-step inverse-square loss bound.
No asymptotic notation, integration, or floating-point comparison. -/
theorem tail_loss (p m ρ μ : ℚ) (hp : 103≤p) (hm : 1<m)
    (hρ : 15/2≤ρ) (hρ9 : ρ≤9) (hμ : 0≤μ) (hμr : μ≤ρ+1/92) :
    1/ρ^2-1/(nextReciprocal p m ρ μ)^2 ≤
      ((34/15)*(691/690))/(p*(p-1657/92))+
      (136/3375)*p/((m-1)*(p-1657/92)) := by
  have hr : 0<ρ := by linarith
  have hp0 : 0<p := by linarith
  have hm0 : 0<m-1 := by linarith
  have hg0 : 0<p-1657/92 := by linarith
  have hgg : p-1657/92≤p-μ-ρ := by linarith
  have hg : 0<p-μ-ρ := lt_of_lt_of_le hg0 hgg
  have hp1 : 0≤p-ρ-1 := by linarith
  have hR : 0≤p-μ := by linarith
  have hi : 1/ρ≤2/15 := (div_le_iff₀ hr).2 (by linarith)
  have hμratio : μ/ρ≤691/690 := by
    apply (div_le_iff₀ hr).2
    linarith
  have hposRatio : 0≤μ/ρ := div_nonneg hμ hr.le
  have hi1 : 0≤1/ρ := div_nonneg (by norm_num) hr.le
  have hcoef1 : 2*(1+1/ρ)*(μ/ρ) ≤ (34/15)*(691/690) := by
    exact mul_le_mul (by linarith) hμratio hposRatio (by norm_num)
  have hpow2 : (1/ρ)^2≤(2/15)^2 := by
    exact pow_le_pow_left₀ hi1 hi 2
  have hpow3 : (1/ρ)^3≤(2/15)^3 := by
    exact pow_le_pow_left₀ hi1 hi 3
  have hc2 : 2*(ρ+1)/ρ^3 ≤ 136/3375 := by
    have he : 2*(ρ+1)/ρ^3=2*(1/ρ)^2+2*(1/ρ)^3 := by field_simp <;> ring
    rw [he]
    nlinarith only [hpow2,hpow3]
  have hden : p*(p-1657/92)≤p*(p-μ-ρ) := mul_le_mul_of_nonneg_left hgg hp0.le
  have hA : (2*(1+1/ρ)*(μ/ρ))/(p*(p-μ-ρ)) ≤
      ((34/15)*(691/690))/(p*(p-1657/92)) :=
    div_le_div₀ (by norm_num) hcoef1 (mul_pos hp0 hg0) hden
  have hRprod : (p-μ)*(p-ρ-1)≤p*p := by
    calc
      _ ≤ (p-μ)*p := mul_le_mul_of_nonneg_left (by linarith) hR
      _ ≤ p*p := mul_le_mul_of_nonneg_right (by linarith) hp0.le
  have hBnumer : (2*(ρ+1)/ρ^3)*((p-μ)*(p-ρ-1)/(m-1)) ≤
      (136/3375)*(p*p/(m-1)) := by
    apply mul_le_mul hc2
    · exact div_le_div_of_nonneg_right hRprod hm0.le
    · exact div_nonneg (mul_nonneg hR hp1) hm0.le
    · norm_num
  have hB0 := div_le_div₀ (show 0≤(136/3375:ℚ)*(p*p/(m-1)) by exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hp0.le hp0.le) hm0.le))
    hBnumer (mul_pos hp0 hg0) hden
  have hB : (2*(ρ+1)/ρ^3)*((p-μ)*(p-ρ-1)/(m-1))/(p*(p-μ-ρ)) ≤
      (136/3375)*p/((m-1)*(p-1657/92)) := by
    calc
      _ ≤ (136/3375)*(p*p/(m-1))/(p*(p-1657/92)) := hB0
      _ = _ := by field_simp
  let Δ := nextReciprocal p m ρ μ-ρ
  have hΔ : 0≤Δ := by
    dsimp [Δ,nextReciprocal]
    have hnn : 0≤ρ*μ+(p-μ)*(p-ρ-1)/(m-1) :=
      add_nonneg (mul_nonneg hr.le hμ) (div_nonneg (mul_nonneg hR hp1) hm0.le)
    have hn := div_nonneg (mul_nonneg (show 0≤ρ+1 by linarith) hnn) (mul_nonneg hp0.le hg.le)
    linarith
  have hsplit : 2*Δ/ρ^3 =
      (2*(1+1/ρ)*(μ/ρ))/(p*(p-μ-ρ))+
      (2*(ρ+1)/ρ^3)*((p-μ)*(p-ρ-1)/(m-1))/(p*(p-μ-ρ)) := by
    dsimp [Δ,nextReciprocal]
    field_simp
    ring
  have hrec : ρ+Δ=nextReciprocal p m ρ μ := by dsimp [Δ]; ring
  have hl := inverseSquareLoss ρ Δ hr hΔ
  rw [hrec,hsplit] at hl
  linarith only [hl,hA,hB]

#print axioms tail_loss
end CyclePilotCoreEnvelope
