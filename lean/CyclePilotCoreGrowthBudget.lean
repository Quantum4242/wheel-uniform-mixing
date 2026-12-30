import CyclePilotCoreTailLoss

namespace CyclePilotCoreEnvelope

/-- A core order that grows by the new prime pays its reciprocal-order
budget by a single telescoping difference, rather than an infinite
geometric series. -/
theorem core_growth_telescope (m p : ℚ) (hm : 1<m) (hp : 103≤p) :
    p/((m-1)*(p-1657/92)) ≤
      (103/(103-1657/92))*(103/102)*(1/(m-1)-1/(m*p-1)) := by
  have hm0 : 0<m-1 := by linarith
  have hp0 : 0<p-1657/92 := by linarith
  have h103 : (0:ℚ)<103-1657/92 := by norm_num
  have hpRatio : p/(p-1657/92)≤103/(103-1657/92) := by
    apply (div_le_div_iff₀ hp0 h103).2
    linarith
  have hmprod : 103*(m-1)≤m*p-1 := by
    have h := mul_nonneg (show 0≤m by linarith) (sub_nonneg.mpr hp)
    nlinarith only [h]
  have hmpos : 0<m*p-1 := lt_of_lt_of_le (mul_pos (by norm_num) hm0) hmprod
  have hrecip : 1/(m*p-1)≤1/(103*(m-1)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hm0) hmprod
  have htel : 1/(m-1)≤(103/102)*(1/(m-1)-1/(m*p-1)) := by
    have he : (1:ℚ)/(103*(m-1))=(1/(m-1))/103 := by field_simp
    rw [he] at hrecip
    linarith only [hrecip]
  calc
    _ = (p/(p-1657/92))*(1/(m-1)) := by field_simp
    _ ≤ (103/(103-1657/92))*(1/(m-1)) :=
      mul_le_mul_of_nonneg_right hpRatio (div_nonneg (by norm_num) hm0.le)
    _ ≤ (103/(103-1657/92))*((103/102)*(1/(m-1)-1/(m*p-1))) :=
      mul_le_mul_of_nonneg_left htel (by norm_num)
    _ = _ := by ring

#print axioms core_growth_telescope
end CyclePilotCoreEnvelope
