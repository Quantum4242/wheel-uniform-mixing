import WheelEightPhysical

noncomputable section
namespace WheelEightClosed
open scoped BigOperators
open Finset WheelOddFamilies WheelPhaseLaw WheelEightLags WheelEightPhysical

theorem late (B:ℝ) (hB:0≤B) : lateLaw 8 B := by
  obtain ⟨x,y,z,a,b,c,hx,hy,hz,hxy,hxz,hyz,hxc,hyc,hzc,ha,hb,hc,hm,h1,h2⟩ :=
    WheelEightClock.exists_samples B hB
  let t : Fin 3→ℝ := ![x,y,z]
  let w : Fin 3→ℝ := ![a,b,c]
  have hinj : Function.Injective t := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [t,hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz] at e ⊢
  have ht : ∀ k,B<t k := by intro k; fin_cases k <;> assumption
  have hw : ∀ k,0<w k := by intro k; fin_cases k <;> assumption
  have htk : ∀ k,Circle.exp (t k)=WheelLabelLaw.sign true := by intro k; fin_cases k <;> assumption
  have hw1 : ∑ k,w k=1 := by simpa [w,Fin.sum_univ_succ,add_assoc] using hm
  let u : Fin 3→Circle := fun k=>Circle.exp (Real.sqrt 2*t k)
  have hr (k:Fin 3) : (u k:ℂ).re=Real.cos (Real.sqrt 2*t k) := by
    change (Circle.exp (Real.sqrt 2*t k):ℂ).re=_
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  have hmean1 : ∑ k,w k*(u k:ℂ).re=0 := by
    simp_rw [hr]
    simpa [w,t,Fin.sum_univ_succ,add_assoc] using h1
  have hmean2 : ∑ k,w k*(u k:ℂ).re^2=1/3 := by
    simp_rw [hr]
    simpa [w,t,Fin.sum_univ_succ,add_assoc] using h2
  have hcenter : ∑ k,w k*((u k:ℂ).re^2-1/3)=0 := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,hw1,hmean2]
    ring
  refine ⟨Fin 3,inferInstance,t,w,by decide,hinj,ht,hw,hw1,?_⟩
  apply WheelPhysical.wheel_uam_from_nonzero_lags (by decide) t w hw1 (fun k=>clock _ (htk k))
  intro d hd
  have hcoeff (k:Fin 3) : WheelPhysical.rimPhase ((Real.sqrt (8+1):ℝ):ℂ) (t k)=vec (u k) :=
    (funext (coefficients_at_time (n:=8) (t k))).symm.trans (coeffs _ (htk k))
  have heq : (∑ k,(w k:ℂ)*WheelFourier.corr (WheelPhysical.rimPhase ((Real.sqrt (8+1):ℝ):ℂ) (t k)) d)=
      ∑ k,(w k:ℂ)*lagForm (u k) d := by
    apply sum_congr rfl
    intro k _
    rw [hcoeff,vec_lags _ d hd]
  change (∑ k,(w k:ℂ)*WheelFourier.corr (WheelPhysical.rimPhase ((Real.sqrt (8+1):ℝ):ℂ) (t k)) d)=0
  rw [heq]
  simp only [lagForm]
  by_cases hp:d.val%2=1
  · simp only [hp,if_true,Complex.ofReal_div,Complex.ofReal_ofNat]
    have he : (∑ k,(w k:ℂ)*((8/3:ℂ)*((u k:ℂ).re:ℂ)))=(8/3:ℂ)*(∑ k,(w k:ℂ)*((u k:ℂ).re:ℂ)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [he]
    have hh : (∑ k,(w k:ℂ)*((u k:ℂ).re:ℂ))=0 := by exact_mod_cast hmean1
    rw [hh,mul_zero]
  · simp only [hp,if_false]
    have hh0 := congrArg (fun r:ℝ=>(r:ℂ)) hcenter
    have hh : (∑ k,(w k:ℂ)*(((u k:ℂ).re:ℂ)^2-1/3))=0 := by
      simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_zero] using hh0
    by_cases he:d.val=4
    · simp only [he,if_true]
      calc
        _ = (8:ℂ)*∑ k,(w k:ℂ)*(((u k:ℂ).re:ℂ)^2-1/3) := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; ring
        _ = 0 := by rw [hh,mul_zero]
    · simp only [he,if_false]
      calc
        _ = (4:ℂ)*∑ k,(w k:ℂ)*(((u k:ℂ).re:ℂ)^2-1/3) := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; ring
        _ = 0 := by rw [hh,mul_zero]
#print axioms late
end WheelEightClosed
