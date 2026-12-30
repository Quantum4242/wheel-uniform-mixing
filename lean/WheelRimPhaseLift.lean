import WheelEvenCharacterTransfer
import CyclePilotTwiceOddPhase

noncomputable section
namespace WheelRimPhaseLift
open scoped BigOperators Topology
open Set Finset WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelLabelLaw WheelCycleLift CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotCorrelation CyclePilotOrbitClosure
set_option maxHeartbeats 1200000
variable {n:ℕ} [NeZero n]

def rimProj (z:I n→Circle) (j:ZMod n) : Circle :=
  if j=0 then z (p n)*z (r 0) else z (r j)

theorem proj_continuous : Continuous (rimProj (n:=n)) := by
  apply continuous_pi
  intro j
  by_cases h:j=0
  · simp only [rimProj,h,ite_true]
    exact Continuous.mul (continuous_apply (p n)) (continuous_apply (r (0:ZMod n)))
  · simpa [rimProj,h] using continuous_apply (r j)

theorem proj_time (t:ℝ) : rimProj (n:=n) (timePhase (frequencies (n:=n)) t)=timePhase (lam (N:=n)) t := by
  funext j
  by_cases h:j=0
  · subst j
    simp only [rimProj,ite_true,timePhase,frequencies,p,r,lam_zero]
    rw [← Circle.exp_add]
    congr 1
    ring
  · simp [rimProj,h,timePhase,frequencies,r]

/-- Restricting the compact legal phase space of the wheel to the rim
is surjective on the legal cycle phase space. No choice of an
arithmetically consistent half-frequency label is required. -/
theorem exists_lift (z:ZMod n→Circle) (hz:legal lam z) :
    ∃ Z:I n→Circle,legal frequencies Z ∧ rimProj Z=z := by
  let S := CyclePilotApproxCriterion.relationSpace (frequencies (n:=n))
  have hc:IsClosed (rimProj '' S) :=
    ((CyclePilotApproxCriterion.relationSpace_closed _).isCompact.image proj_continuous).isClosed
  have hsub:timePhase (lam (N:=n)) '' Ioi (0:ℝ) ⊆ rimProj '' S := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨timePhase frequencies t,timePhase_legal _ _,proj_time t⟩
  have hmem : z∈closure (timePhase (lam (N:=n)) '' Ioi (0:ℝ)) := by
    rw [legal_phase_closure _ _ (by norm_num)]
    exact hz
  exact (closure_minimal hsub hc) hmem

/-- Free hub clock rotation, keeping all nonconstant rim modes fixed. -/
def rotateClock (Z:I n→Circle) (b:Bool) : I n→Circle :=
  fun i=>Z i*(sign b/Z (.inl ()))^qtag i

theorem rotate_legal (Z:I n→Circle) (hZ:legal frequencies Z)
    (hq:sound frequencies (qtag (n:=n))) (b:Bool) : legal frequencies (rotateClock Z b) := by
  intro w hw
  let u:=sign b/Z (.inl ())
  simp only [rotateClock,mul_zpow,prod_mul_distrib,← zpow_mul,hZ w hw,one_mul]
  have he (S:Finset (I n)) : ∏ i∈S,u^(qtag i*w i)=u^(∑ i∈S,qtag i*w i) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp [hi,ih,zpow_add]
  change ∏ i,u^(qtag i*w i)=1
  rw [he,show ∑ i,qtag i*w i=0 by simpa [tag,zsmul_eq_mul,mul_comm] using hq w hw,zpow_zero]

theorem rotate_sign (Z:I n→Circle) (b:Bool) :
    rotateClock Z b (.inl ())=sign b := by simp [rotateClock,qtag,div_eq_mul_inv,mul_left_comm,mul_comm]

def atom (Z:I n→Circle) (hZ:legal frequencies Z) (hq:sound frequencies (qtag (n:=n))) (b:Bool) : ClockPhase n :=
  ⟨rotateClock Z b,rotate_legal Z hZ hq b,by rw [rotate_sign]; change (sign b:ℂ).re=0; cases b <;> simp [sign_coe]⟩

theorem atom_nonzero (Z:I n→Circle) (hZ:legal frequencies Z) (hq:sound frequencies (qtag (n:=n))) (b:Bool)
    (j:ZMod n) (hj:j≠0) : coefficients (atom Z hZ hq b).val j=(rimProj Z j:ℂ) := by
  simp [atom,rotateClock,qtag,coefficients,rimProj,r,hj]

theorem atom_zero_opposite (Z:I n→Circle) (hZ:legal frequencies Z) (hq:sound frequencies (qtag (n:=n))) :
    coefficients (atom Z hZ hq false).val 0= -coefficients (atom Z hZ hq true).val 0 := by
  simp only [atom,coefficients,if_pos rfl,rotateClock,qtag,p,r,zpow_one,zpow_neg_one,
    Circle.coe_mul,Circle.coe_div,Circle.coe_inv,sign_coe,Bool.false_eq_true,ite_false,ite_true]
  have hz:(Z (.inl ()):ℂ)≠0 := Circle.coe_ne_zero _
  have hi:Complex.I≠0 := Complex.I_ne_zero
  field_simp
  ring

#print axioms exists_lift
#print axioms rotate_legal
#print axioms atom_zero_opposite
end WheelRimPhaseLift
