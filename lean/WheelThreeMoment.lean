import WheelSquareEvenReference

noncomputable section
namespace WheelThreeMoment

/-- Three separated clock samples, chosen from open intervals rather
than numerically optimized times, support the exact first and second
moments needed for the eight-rim secondary clock. -/
theorem weights (x y z:ℝ) (hx:-1≤x) (hx':x< -3/4) (hy:-1/8<y) (hy':y<1/8)
    (hz:3/4<z) (hz':z≤1) :
    ∃ a b c:ℝ, 0<a ∧ 0<b ∧ 0<c ∧ a+b+c=1 ∧ a*x+b*y+c*z=0 ∧ a*x^2+b*y^2+c*z^2=1/3 := by
  have hxy:x<y := by linarith
  have hyz:y<z := by linarith
  have hxz:x<z := hxy.trans hyz
  have hA:0<1/3+y*z := by
    have h := mul_nonneg (show 0≤y+1/8 by linarith) (show 0≤z by linarith)
    nlinarith
  have hC:0<1/3+x*y := by
    have h := mul_nonneg (show 0≤-x by linarith) (show 0≤1/8-y by linarith)
    nlinarith
  have hB:1/3+x*z<0 := by
    have hh := mul_lt_mul_of_pos_right hx' (show 0<z by linarith)
    nlinarith
  let a:ℝ := (1/3+y*z)/((x-y)*(x-z))
  let b:ℝ := (1/3+x*z)/((y-x)*(y-z))
  let c:ℝ := (1/3+x*y)/((z-x)*(z-y))
  have ha:0<a := div_pos hA (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  have hb:0<b := div_pos_of_neg_of_neg hB (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have hc:0<c := div_pos hC (mul_pos (by linarith) (by linarith))
  have hxy':x-y≠0 := by linarith
  have hyx':y-x≠0 := by linarith
  have hxz':x-z≠0 := by linarith
  have hzx':z-x≠0 := by linarith
  have hyz':y-z≠0 := by linarith
  have hzy':z-y≠0 := by linarith
  refine ⟨a,b,c,ha,hb,hc,?_,?_,?_⟩ <;>
    dsimp [a,b,c] <;> field_simp [hxy',hyx',hxz',hzx',hyz',hzy'] <;> ring

#print axioms weights
end WheelThreeMoment
