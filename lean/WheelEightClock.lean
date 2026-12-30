import WheelThreeMoment
import WheelClockTransfer
import WheelLabelLaw
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace WheelEightClock
open scoped Topology BigOperators
open Set Finset CyclePilotPhaseCriterion CyclePilotCharacterWindow WheelClockTransfer WheelLabelLaw
set_option maxHeartbeats 1000000

def ω (b:Bool) : ℝ := if b then Real.sqrt 2 else 1

theorem all_legal (z:Bool→Circle) : legal ω z := by
  intro w hw
  have he : (w false:ℝ)+(w true:ℝ)*Real.sqrt 2=0 := by
    simpa [ω,Fintype.sum_bool,add_comm] using hw
  have ht:w true=0 := by
    by_contra hn
    have hne:(w true:ℝ)≠0 := by exact_mod_cast hn
    apply irrational_sqrt_two.ne_rational (-w false) (w true)
    field_simp
    push_cast
    linarith
  have hf:w false=0 := by rw [ht,Int.cast_zero,zero_mul,add_zero] at he; exact_mod_cast he
  simp [Fintype.prod_bool,hf,ht]

/-- The physical secondary clock t=π/2 mod 2π has dense cosine samples
of the independent √2 oscillator, on every positive-time tail. -/
theorem sample_interval (B l r:ℝ) (hB:0≤B) (v:Circle) (hl:l<(v:ℂ).re) (hr:(v:ℂ).re<r) :
    ∃ t:ℝ,B<t ∧ Circle.exp t=sign true ∧ l<Real.cos (Real.sqrt 2*t) ∧ Real.cos (Real.sqrt 2*t)<r := by
  let z : Bool→Circle := fun b=>if b then v else sign true
  let U : Set (Bool→Circle) := (fun z=>(z true:ℂ).re) ⁻¹' Ioo l r
  have hU:IsOpen U := isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply true)))
  have hzU:z∈U := by exact ⟨hl,hr⟩
  have hmem : z∈closure (timePhase ω '' {t | B<t ∧ timePhase ω t false=sign true}) := by
    rw [clock_closure ω false (by norm_num [ω]) (sign true) B hB]
    exact ⟨all_legal z,rfl⟩
  obtain ⟨f,hf,⟨t,ht,rfl⟩⟩ := mem_closure_iff.mp hmem U hU hzU
  have hcos : ((timePhase ω t true:Circle):ℂ).re=Real.cos (Real.sqrt 2*t) := by
    change (Circle.exp (Real.sqrt 2*t):ℂ).re = _
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  have hI : ((timePhase ω t true:Circle):ℂ).re∈Ioo l r := hf
  rw [hcos] at hI
  exact ⟨t,ht.1,by simpa [timePhase,ω] using ht.2,hI.1,hI.2⟩

theorem exists_samples (B:ℝ) (hB:0≤B) :
    ∃ x y z a b c:ℝ,
      B<x ∧ B<y ∧ B<z ∧ x≠y ∧ x≠z ∧ y≠z ∧
      Circle.exp x=sign true ∧ Circle.exp y=sign true ∧ Circle.exp z=sign true ∧
      0<a ∧ 0<b ∧ 0<c ∧ a+b+c=1 ∧
      a*Real.cos (Real.sqrt 2*x)+b*Real.cos (Real.sqrt 2*y)+c*Real.cos (Real.sqrt 2*z)=0 ∧
      a*Real.cos (Real.sqrt 2*x)^2+b*Real.cos (Real.sqrt 2*y)^2+c*Real.cos (Real.sqrt 2*z)^2=1/3 := by
  obtain ⟨x,hx,hxc,hxl,hxu⟩ := sample_interval B (-5/4) (-3/4) hB (-1) (by norm_num) (by norm_num)
  obtain ⟨y,hy,hyc,hyl,hyu⟩ := sample_interval B (-1/8) (1/8) hB (sign true) (by norm_num [sign_coe]) (by norm_num [sign_coe])
  obtain ⟨z,hz,hzc,hzl,hzu⟩ := sample_interval B (3/4) (5/4) hB 1 (by norm_num) (by norm_num)
  obtain ⟨a,b,c,ha,hb,hc,hm,h1,h2⟩ := WheelThreeMoment.weights
    (Real.cos (Real.sqrt 2*x)) (Real.cos (Real.sqrt 2*y)) (Real.cos (Real.sqrt 2*z))
    (Real.neg_one_le_cos _) hxu hyl hyu hzl (Real.cos_le_one _)
  have hxy:x≠y := by intro e; rw [e] at hxu; linarith
  have hxz:x≠z := by intro e; rw [e] at hxu; linarith
  have hyz:y≠z := by intro e; rw [e] at hyu; linarith
  exact ⟨x,y,z,a,b,c,hx,hy,hz,hxy,hxz,hyz,hxc,hyc,hzc,ha,hb,hc,hm,h1,h2⟩

#print axioms exists_samples
end WheelEightClock
