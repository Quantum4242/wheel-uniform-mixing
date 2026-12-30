import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CyclePilotCoreEnvelope

def B (p m ρ E : ℚ) : ℚ :=
  let u := ρ+1/(p-E)
  let g := p-u-ρ
  ρ+(ρ+1)*ρ*u/(p*g)+(ρ+1)*p/((m-1)*g)

def introMargin (m p δ : ℚ) : ℚ := (m-1)*p*δ/(m-1+(p-1)*(m+δ))

theorem introSeeds : (1:ℚ)/3 < introMargin 15 11 (2/5) ∧
    (1:ℚ)/3 < introMargin 15 13 (2/5) ∧
    (1:ℚ)/3 < introMargin 105 11 (17/50) ∧
    (1:ℚ)/3 < introMargin 105 13 (17/50) := by norm_num [introMargin]

theorem introMargin_mono (m₀ m p δ : ℚ) (hm₀ : 1<m₀) (hm : m₀≤m)
    (hp : 1<p) (hδ : 0<δ) : introMargin m₀ p δ ≤ introMargin m p δ := by
  have h1 : 0<m₀-1+(p-1)*(m₀+δ) := by nlinarith [mul_pos (sub_pos.mpr hp) (show 0<m₀+δ by linarith)]
  have h2 : 0<m-1+(p-1)*(m+δ) := by nlinarith [mul_pos (sub_pos.mpr hp) (show 0<m+δ by linarith)]
  unfold introMargin
  apply (div_le_div_iff₀ h1 h2).2
  have hh : 0 ≤ (m-m₀)*p*δ*(p-1)*(1+δ) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by linarith)) hδ.le) (by linarith)) (by linarith)
  nlinarith only [hh]

theorem initialE3 (p m : ℚ) (hp : 17≤p) (hm : 15≤m) :
    (3*(m-1)*p+(3*m+1)*(p-3)*(p-4))/((m-1)*p*(p-6)) < 7/2 := by
  have hm1 : 0<m-1 := by linarith
  have hp1 : 0<p := by linarith
  have hp6 : 0<p-6 := by linarith
  have hc : (3*m+1)/(m-1) ≤ 23/7 := (div_le_iff₀ hm1).2 (by linarith)
  have hquad : 0≤(p-3)*(p-4) := mul_nonneg (by linarith) (by linarith)
  have haux : 0≤(p-17)*(3*p+37) := mul_nonneg (by linarith) (by linarith)
  calc
    _ = (3*p+((3*m+1)/(m-1))*(p-3)*(p-4))/(p*(p-6)) := by
      field_simp
    _ ≤ (3*p+(23/7)*(p-3)*(p-4))/(p*(p-6)) := by
      apply div_le_div_of_nonneg_right _ (mul_pos hp1 hp6).le
      have hh := mul_le_mul_of_nonneg_right hc hquad
      nlinarith only [hh]
    _ < _ := by
      apply (div_lt_iff₀ (mul_pos hp1 hp6)).2
      nlinarith only [haux]

theorem secondAt13 (m : ℚ) (hm : 165≤m) :
    (3*(m-1)*13+(3*m+1)*10*9)/((m-1)*13*7) < 7/2 := by
  apply (div_lt_iff₀ (show 0<(m-1)*13*7 by nlinarith)).2
  linarith

theorem earlyBounds : B 17 165 (7/2) 5 < 3882/1000 ∧
    B 19 165 (3882/1000) 5 < 4286/1000 ∧
    B 23 165 (4286/1000) 5 < 4636/1000 ∧ (4636:ℚ)/1000 < 5 ∧
    B 29 165 5 7 < 107/20 := by norm_num [B]

theorem lateBounds :
    B 31 4785 (107/20) 7 < 5644/1000 ∧
    B 37 4785 (5644/1000) 7 < 5871/1000 ∧
    B 41 4785 (5871/1000) 7 < 6072/1000 ∧
    B 43 4785 (6072/1000) 7 < 6272/1000 ∧
    B 47 4785 (6272/1000) 7 < 6452/1000 ∧
    B 53 4785 (6452/1000) 7 < 6601/1000 ∧
    B 59 4785 (6601/1000) 7 < 6727/1000 ∧
    B 61 4785 (6727/1000) 7 < 6851/1000 ∧
    B 67 4785 (6851/1000) 7 < 6957/1000 ∧
    B 71 4785 (6957/1000) 7 < 7055/1000 ∧
    B 73 4785 (7055/1000) 9 < 7151/1000 ∧
    B 79 4785 (7151/1000) 9 < 7235/1000 ∧
    B 83 4785 (7235/1000) 9 < 7314/1000 ∧
    B 89 4785 (7314/1000) 9 < 7384/1000 ∧
    B 97 4785 (7384/1000) 9 < 7444/1000 ∧
    B 101 4785 (7444/1000) 9 < 7500/1000 := by norm_num [B]

#print axioms introSeeds
#print axioms introMargin_mono
#print axioms initialE3
#print axioms secondAt13
#print axioms earlyBounds
#print axioms lateBounds
end CyclePilotCoreEnvelope
