import WheelTentDensity

noncomputable section
namespace WheelTentMoments
open scoped BigOperators
open Finset WheelTentKernel WheelTentBudget WheelTentDensity WheelGridMoments
set_option maxHeartbeats 1000000

theorem real_harmonic (z:Circle) (r:ℤ) :
    ((2*((z:ℂ)^r).re:ℝ):ℂ)=(z:ℂ)^r+(z:ℂ)^(-r) := by
  rw [← Complex.add_conj,map_zpow₀,← Circle.coe_inv_eq_conj,Circle.coe_inv,inv_zpow,zpow_neg]

theorem P_complex (l:ℕ) (z:Circle) :
    (P l z:ℂ)=(1-(δ l:ℂ))*kernel (window l) z/(S l:ℂ)+(δ l:ℂ)+
      (b l 1:ℂ)*((z:ℂ)^1+(z:ℂ)^(-1:ℤ))+
      (b l 2:ℂ)*((z:ℂ)^2+(z:ℂ)^(-2:ℤ)) := by
  unfold P
  push_cast
  rw [← kernel_nonneg]
  have e1 : (2:ℂ)*((z:ℂ).re:ℂ)=(z:ℂ)+(z:ℂ)^(-1:ℤ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,zpow_one] using real_harmonic z 1
  have e2 : (2:ℂ)*(((z:ℂ)^2).re:ℂ)=(z:ℂ)^2+(z:ℂ)^(-2:ℤ) := by
    have hh := real_harmonic z ((2:ℕ):ℤ)
    rw [zpow_natCast] at hh
    push_cast at hh
    exact hh
  rw [show (2:ℂ)*(b l 1:ℂ)*((z:ℂ).re:ℂ)=(b l 1:ℂ)*(2*((z:ℂ).re:ℂ)) by ring,
    show (2:ℂ)*(b l 2:ℂ)*(((z:ℂ)^2).re:ℂ)=(b l 2:ℂ)*(2*(((z:ℂ)^2).re:ℂ)) by ring,e1,e2]
  simp

theorem harmonic_grid {s:ℕ} [NeZero s] (η:Circle) (r k:ℤ) (hr:|r|≤2) (hk:|k|≤3) (hs:6≤s) :
    ∑ j:ZMod s,((grid η j:ℂ)^r+(grid η j:ℂ)^(-r))*(grid η j:ℂ)^k =
      (if r+k=0 then (s:ℂ) else 0)+(if -r+k=0 then (s:ℂ) else 0) := by
  simp_rw [add_mul,← zpow_add₀ (Circle.coe_ne_zero (grid η _)),sum_add_distrib]
  rw [grid_sum η _ (by have := abs_le.mp hr; have := abs_le.mp hk; apply abs_lt.mpr; omega),
      grid_sum η _ (by have := abs_le.mp hr; have := abs_le.mp hk; apply abs_lt.mpr; omega)]

theorem matched {s l:ℕ} [NeZero s] (he:s=2*l+3) (hl:31≤l) (η:Circle) (k:ℤ) (hk:|k|≤3) :
    ∑ j:ZMod s,(P l (grid η j):ℂ)*(grid η j:ℂ)^k =
       (s:ℂ)*(if k=0 then 1 else (ρ l:ℂ)) := by
  have hS:0<S l := by unfold S; positivity
  have hSC:(S l:ℂ)≠0 := by exact_mod_cast hS.ne'
  have hker := kernel_grid_three (s:=s) (L:=2*l) (by omega) (window l) η k hk
  have hker' : ∑ j:ZMod s,kernel (window l) (grid η j)*(grid η j:ℂ)^k =
      (s:ℂ)*((S l-loss l k.natAbs:ℝ):ℂ) := by
    rw [hker,coeff l (by omega) k hk]
  simp_rw [P_complex,show ∀ u v w x t:ℂ,(u+v+w+x)*t=u*t+v*t+w*t+x*t by intros; ring]
  simp only [sum_add_distrib]
  have h1 : (∑ j:ZMod s,(1-(δ l:ℂ))*kernel (window l) (grid η j)/(S l:ℂ)*(grid η j:ℂ)^k)=
      (1-(δ l:ℂ))/(S l:ℂ)*((s:ℂ)*((S l-loss l k.natAbs:ℝ):ℂ)) := by
    simp_rw [show ∀ a b z t:ℂ,a*b/z*t=(a/z)*(b*t) by intros; ring,← mul_sum,hker']
  rw [h1,← mul_sum,grid_sum η _ (by omega)]
  simp_rw [mul_assoc]
  rw [← mul_sum,← mul_sum]
  rw [show (∑ j:ZMod s,((grid η j:ℂ)^1+(grid η j:ℂ)^(-1:ℤ))*(grid η j:ℂ)^k)=_ from
        harmonic_grid η 1 k (by decide) hk (by omega),
      show (∑ j:ZMod s,((grid η j:ℂ)^2+(grid η j:ℂ)^(-2:ℤ))*(grid η j:ℂ)^k)=_ from
        harmonic_grid η 2 k (by decide) hk (by omega)]
  obtain ⟨hk1,hk2⟩:=abs_le.mp hk
  interval_cases k <;> simp [ρ,b,F,loss,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul] <;> field_simp [hSC] <;> ring

#print axioms matched
end WheelTentMoments
