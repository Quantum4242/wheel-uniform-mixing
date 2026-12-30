import WheelSectorBudget
import WheelTentBudget

noncomputable section
namespace WheelSquareEvenBudget
open CyclePilotCorrelatedCategories
set_option maxHeartbeats 1000000

/-- Equal-group category mass positivity in three scalar inequalities. -/
theorem equal_mass_pos (M c d:ℝ) (hM:1<M)
    (h₁:0<1+2*(M-1)*c+(M-1)^2*d)
    (h₂:0<1+(M-2)*c-(M-1)*d)
    (h₃:0<1-2*c+d) : ∀ s t:Bool,0<mass M M c d s t := by
  have h0:0<M := by linarith
  intro s t
  cases s <;> cases t
  · have he : mass M M c d false false=(M-1)^2*(1-2*c+d)/(M*M) := by
      simp [mass,marginal,joint]; field_simp; ring
    rw [he]
    exact div_pos (mul_pos (sq_pos_of_pos (by linarith)) h₃) (mul_pos h0 h0)
  · have he : mass M M c d false true=(M-1)*(1+(M-2)*c-(M-1)*d)/(M*M) := by
      simp [mass,marginal,joint]; field_simp; ring
    rw [he]
    exact div_pos (mul_pos (by linarith) h₂) (mul_pos h0 h0)
  · have he : mass M M c d true false=(M-1)*(1+(M-2)*c-(M-1)*d)/(M*M) := by
      simp [mass,marginal,joint]; field_simp; ring
    rw [he]
    exact div_pos (mul_pos (by linarith) h₂) (mul_pos h0 h0)
  · unfold mass joint
    apply div_pos _ (mul_pos h0 h0)
    nlinarith

/-- The normalized two-law construction has a strict margin, with no
fixed Haar fraction or separate correction scaling search. -/
theorem parameters (T M ρ:ℝ) (hT:2000≤T) (hM:1<M) (hMb:M≤15*(T+2)/16)
    (hρ:(947/1000:ℝ)<ρ) (hρ1:ρ≤1) :
    ∃ c d a b:ℝ, c< -1/T ∧ 4*c+(2*T-2)*d=0 ∧
      0≤a ∧ 0<b ∧ b+a=1 ∧ a=4*c*(1-1/ρ) ∧
      (∀ u v,0<mass M M (c/(b*ρ)) (d/(b*ρ)) u v) ∧
      (∀ u v,0<mass M M (1/4) (d/(4*c)) u v) := by
  let k:ℝ := 1001/1000
  let c:ℝ := -k/T
  let d:ℝ := -2*c/(T-1)
  let a:ℝ := 4*c*(1-1/ρ)
  let b:ℝ := 1-a
  have hT0:0<T := by linarith
  have hT1:0<T-1 := by linarith
  have hr:0<ρ := by linarith
  have hk:0<k := by norm_num [k]
  have hc:c<0 := div_neg_of_neg_of_pos (by linarith) hT0
  have hd:0<d := by dsimp [d]; exact div_pos (by linarith) hT1
  have hcin:c< -1/T := by dsimp [c,k]; gcongr; norm_num
  have hodd:4*c+(2*T-2)*d=0 := by dsimp [d]; field_simp; ring
  have hminus:0≤1/ρ-1 := by have hh : (1:ℝ)≤1/ρ := (le_div_iff₀ hr).mpr (by simpa using hρ1); linarith
  have hsmall:1/ρ-1<1/16 := by
    have hh : 1/ρ < 17/16 := (div_lt_iff₀ hr).mpr (by linarith)
    linarith
  have ha:0≤a := by dsimp [a]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hab:a<1/1000 := by
    have hcsmall : -c<1/1000 := by dsimp [c,k]; rw [neg_div,neg_neg]; apply (div_lt_iff₀ hT0).mpr; linarith
    have he:a=4*(-c)*(1/ρ-1) := by dsimp [a]; ring
    rw [he]
    have h1 := mul_lt_mul_of_pos_left hsmall (show 0<4*(-c) by linarith)
    nlinarith
  have hb:0<b := by dsimp [b]; linarith
  have hR:946/1000<b*ρ := by
    have h1:999/1000<b := by dsimp [b]; linarith
    nlinarith [mul_lt_mul_of_pos_right h1 hr,mul_lt_mul_of_pos_left hρ (by norm_num:0<(999/1000:ℝ))]
  have hx:0<M-1 := by linarith
  have hxT:M-1<T-1 := by linarith
  have hbT:(M-1)/T≤939/1000 := (div_le_iff₀ hT0).mpr (by linarith)
  have hcx:-(M-1)*c≤941/1000 := by
    have he : -(M-1)*c=k*((M-1)/T) := by dsimp [c]; ring
    rw [he]
    have := mul_le_mul_of_nonneg_left hbT hk.le
    norm_num [k] at this ⊢
    linarith
  have hdx:(M-1)*d<2/1000 := by
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hT1).mpr
    linarith
  have hjoint : -(501/1000:ℝ)<2*(M-1)*c+(M-1)^2*d := by
    have he:2*(M-1)*c+(M-1)^2*d =
        (-2*c/(T-1))*((M-1)-(T-1)/2)^2+c*(T-1)/2 := by
      dsimp [d]; field_simp; ring
    have h0:0≤(-2*c/(T-1))*((M-1)-(T-1)/2)^2 := mul_nonneg hd.le (sq_nonneg _)
    have h1: -(501/1000:ℝ)<c*(T-1)/2 := by
      dsimp [c,k]
      apply (lt_div_iff₀ (by norm_num : 0<(2:ℝ))).mpr
      rw [div_mul_eq_mul_div]
      apply (lt_div_iff₀ hT0).mpr
      linarith
    rw [he]; linarith
  refine ⟨c,d,a,b,hcin,hodd,ha,hb,by dsimp [b]; ring,rfl,?_,?_⟩
  · apply equal_mass_pos M _ _ hM
    · have hbr:0<b*ρ := by positivity
      have he : 1+2*(M-1)*(c/(b*ρ))+(M-1)^2*(d/(b*ρ)) =
          (b*ρ+2*(M-1)*c+(M-1)^2*d)/(b*ρ) := by field_simp <;> ring
      rw [he]; exact div_pos (by linarith) hbr
    · have hbr:0<b*ρ := by positivity
      have he:1+(M-2)*(c/(b*ρ))-(M-1)*(d/(b*ρ)) =
          (b*ρ+(M-2)*c-(M-1)*d)/(b*ρ) := by field_simp <;> ring
      rw [he]; exact div_pos (by linarith) hbr
    · have hbr:0<b*ρ := by positivity
      have hcn: c/(b*ρ)<0 := div_neg_of_neg_of_pos hc hbr
      have hdp:0<d/(b*ρ) := div_pos hd hbr
      linarith
  · have he:d/(4*c)= -1/(2*(T-1)) := by dsimp [d]; field_simp [hc.ne]; ring
    rw [he]
    apply equal_mass_pos M _ _ hM
    · have h : (M-1)^2/(2*(T-1))≤(M-1)/2 := by
        apply (div_le_iff₀ (by positivity : 0<2*(T-1))).mpr
        nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxT.le)]
      have hh : (M-1)^2*(-1/(2*(T-1)))= -((M-1)^2/(2*(T-1))) := by ring
      rw [hh]; linarith
    · have hd': -1/(2*(T-1))<0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      nlinarith [mul_nonneg hx.le (neg_nonneg.mpr hd'.le)]
    · have hh : (-1:ℝ)/(2*(T-1))> -1/2 := by apply (lt_div_iff₀ (by positivity : 0<2*(T-1))).mpr; linarith
      linarith

#print axioms parameters
end WheelSquareEvenBudget
