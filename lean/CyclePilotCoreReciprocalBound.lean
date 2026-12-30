import CyclePilotCoreEnvelope

namespace CyclePilotCoreEnvelope

def nextReciprocal (p m ρ μ : ℚ) : ℚ :=
  ρ+(ρ+1)*(ρ*μ+(p-μ)*(p-ρ-1)/(m-1))/(p*(p-μ-ρ))

/-- The numerical envelope survives increases in prime and core order. -/
theorem reciprocalBound (p p₀ m m₀ ρ μ u : ℚ)
    (hp : p₀≤p) (hm : m₀≤m) (hm0 : 1<m₀)
    (hr : 0≤ρ) (hμ : 0≤μ) (hμu : μ≤u) (hg0 : 0<p₀-u-ρ) :
    nextReciprocal p m ρ μ ≤
      ρ+(ρ+1)*ρ*u/(p₀*(p₀-u-ρ))+(ρ+1)*p₀/((m₀-1)*(p₀-u-ρ)) := by
  have hu : 0≤u := hμ.trans hμu
  have hp0 : 0<p₀ := by linarith
  have hp1 : 0<p := hp0.trans_le hp
  have hm1 : 0<m-1 := by linarith
  have hm01 : 0<m₀-1 := by linarith
  have hg : 0<p-μ-ρ := by linarith
  have hgg : p₀-u-ρ≤p-μ-ρ := by linarith
  have hden := mul_le_mul hp hgg hg0.le hp1.le
  have hn : (ρ+1)*ρ*μ ≤ (ρ+1)*ρ*u :=
    mul_le_mul_of_nonneg_left hμu (mul_nonneg (by linarith) hr)
  have hfirst := div_le_div₀ (mul_nonneg (mul_nonneg (by linarith : 0≤ρ+1) hr) hu) hn (mul_pos hp0 hg0) hden
  have hpoly : (p-μ)*(p-ρ-1) ≤ p*p := by
    calc
      _ ≤ (p-μ)*p := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ p*p := mul_le_mul_of_nonneg_right (by linarith) hp1.le
  have halgebra : (p-μ)*(p-ρ-1)/(m-1) ≤ p*p/(m₀-1) :=
    div_le_div₀ (mul_nonneg hp1.le hp1.le) hpoly hm01 (by linarith)
  have hmiddle : (ρ+1)*((p-μ)*(p-ρ-1)/(m-1))/(p*(p-μ-ρ)) ≤
      (ρ+1)*p/((m₀-1)*(p-μ-ρ)) := by
    calc
      _ ≤ (ρ+1)*(p*p/(m₀-1))/(p*(p-μ-ρ)) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hp1 hg).le
        exact mul_le_mul_of_nonneg_left halgebra (by linarith)
      _ = _ := by field_simp
  have hratio : p/(p-μ-ρ) ≤ p₀/(p₀-u-ρ) := by
    apply (div_le_div_iff₀ hg hg0).2
    have hA := mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hu hr)
    have hB := mul_nonneg hp0.le (sub_nonneg.mpr hμu)
    nlinarith only [hA,hB]
  have hlast : (ρ+1)*p/((m₀-1)*(p-μ-ρ)) ≤ (ρ+1)*p₀/((m₀-1)*(p₀-u-ρ)) := by
    have hfactor : 0≤(ρ+1)/(m₀-1) := div_nonneg (by linarith) hm01.le
    have hh := mul_le_mul_of_nonneg_left hratio hfactor
    calc
      _ = ((ρ+1)/(m₀-1))*(p/(p-μ-ρ)) := by field_simp
      _ ≤ ((ρ+1)/(m₀-1))*(p₀/(p₀-u-ρ)) := hh
      _ = _ := by field_simp
  unfold nextReciprocal
  have he : (ρ+1)*(ρ*μ+(p-μ)*(p-ρ-1)/(m-1))/(p*(p-μ-ρ)) =
    (ρ+1)*ρ*μ/(p*(p-μ-ρ)) + (ρ+1)*((p-μ)*(p-ρ-1)/(m-1))/(p*(p-μ-ρ)) := by ring
  rw [he]
  linarith only [hfirst, hmiddle, hlast]

#print axioms reciprocalBound
end CyclePilotCoreEnvelope
