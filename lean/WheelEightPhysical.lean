import WheelEightLags

noncomputable section
namespace WheelEightPhysical
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies CyclePilotCorrelation CyclePilotOddGapCount CyclePilotPhaseCriterion WheelOddReference WheelLabelLaw WheelEightLags
set_option maxHeartbeats 1500000

private theorem l1 : lam (1:ZMod 8)=Real.sqrt 2 := by
  rw [lam_cos]
  change 2*Real.cos (2*Real.pi*1/8)=_
  rw [show (2*Real.pi*1/8:ℝ)=Real.pi/4 by ring,Real.cos_pi_div_four]
  ring
private theorem l2 : lam (2:ZMod 8)=0 := by
  rw [lam_cos]
  change 2*Real.cos (2*Real.pi*2/8)=_
  rw [show (2*Real.pi*2/8:ℝ)=Real.pi/2 by ring,Real.cos_pi_div_two,mul_zero]
private theorem l3 : lam (3:ZMod 8)= -Real.sqrt 2 := by
  rw [lam_cos]
  change 2*Real.cos (2*Real.pi*3/8)=_
  rw [show (2*Real.pi*3/8:ℝ)=Real.pi-Real.pi/4 by ring,Real.cos_pi_sub,Real.cos_pi_div_four]
  ring
private theorem l4 : lam (4:ZMod 8)= -2 := by
  rw [lam_cos]
  change 2*Real.cos (2*Real.pi*4/8)=_
  rw [show (2*Real.pi*4/8:ℝ)=Real.pi by ring,Real.cos_pi]
  ring

theorem q8 : q 8=3 := by norm_num [q]
private theorem exp4 (t:ℝ) (ht:Circle.exp t=sign true) : (Circle.exp (4*t):ℂ)=1 := by
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Circle.exp_natCast_mul,ht,Circle.coe_pow,sign_coe]
  norm_num [pow_succ,Complex.I_mul_I]
private theorem expneg2 (t:ℝ) (ht:Circle.exp t=sign true) : (Circle.exp ((-2)*t):ℂ)= -1 := by
  rw [show (-2:ℝ)= -(2:ℕ) by norm_num,neg_mul,Circle.exp_neg,Circle.exp_natCast_mul,ht,Circle.coe_inv,Circle.coe_pow,sign_coe]
  norm_num [pow_two,Complex.I_mul_I]

theorem coeffs (t:ℝ) (ht:Circle.exp t=sign true) :
    coefficients (timePhase (frequencies (n:=8)) t) = vec (Circle.exp (Real.sqrt 2*t)) := by
  funext j
  by_cases hj:j=0
  · subst j
    have hv : vec (Circle.exp (Real.sqrt 2*t)) 0=1/3 := by rfl
    rw [hv]
    simp only [coefficients,ite_true,q8,timePhase,frequencies]
    rw [show (1+3:ℝ)=4 by norm_num,show (1-3:ℝ)=-2 by norm_num,exp4 t ht,expneg2 t ht]
    norm_num
  · simp only [coefficients,if_neg hj,timePhase,frequencies,r]
    fin_cases j
    · exact False.elim (hj rfl)
    · change (Circle.exp (lam (1:ZMod 8)*t):ℂ)=_
      rw [l1]; rfl
    · change (Circle.exp (lam (2:ZMod 8)*t):ℂ)=1
      rw [l2,zero_mul,Circle.exp_zero,Circle.coe_one]
    · change (Circle.exp (lam (3:ZMod 8)*t):ℂ)=starRingEnd ℂ (Circle.exp (Real.sqrt 2*t):ℂ)
      rw [l3,neg_mul,Circle.exp_neg,Circle.coe_inv_eq_conj]
    · change (Circle.exp (lam (4:ZMod 8)*t):ℂ)= -1
      rw [l4,expneg2 t ht]
    · change (Circle.exp (lam (-3:ZMod 8)*t):ℂ)=starRingEnd ℂ (Circle.exp (Real.sqrt 2*t):ℂ)
      rw [lam_neg,l3,neg_mul,Circle.exp_neg,Circle.coe_inv_eq_conj]
    · change (Circle.exp (lam (-2:ZMod 8)*t):ℂ)=1
      rw [lam_neg,l2,zero_mul,Circle.exp_zero,Circle.coe_one]
    · change (Circle.exp (lam (-1:ZMod 8)*t):ℂ)=_
      rw [lam_neg,l1]; rfl

theorem clock (t:ℝ) (ht:Circle.exp t=sign true) :
    Real.sin (t*Real.sqrt (8+1))^2=1 := by
  apply (clock_at_time (n:=8) t).mp
  change (Circle.exp (q 8*t):ℂ).re=0
  rw [q8,show (3:ℝ)=(3:ℕ) by norm_num,Circle.exp_natCast_mul,ht,Circle.coe_pow,sign_coe]
  norm_num [pow_succ,Complex.I_mul_I]

#print axioms coeffs
#print axioms clock
end WheelEightPhysical
