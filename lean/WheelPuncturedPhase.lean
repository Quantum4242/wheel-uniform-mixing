import WheelRimPhaseLift

noncomputable section
namespace WheelPuncturedPhase
open scoped BigOperators
open Finset WheelPhaseLaw WheelMeasureLaw WheelOddFamilies WheelEvenSeedLaw WheelRimPhaseLift WheelLabelLaw WheelOddReference
open CyclePilotPhaseCriterion CyclePilotCharacterWindow CyclePilotTwiceOddPhase CyclePilotCorrelation
set_option maxHeartbeats 1500000

/-- Signed rim readout with just the two hub-modified entries removed.
The hub clock fair signs cancel exactly those missing pair terms. -/
def punctured {n:ℕ} [NeZero n] (z:ZMod n→Circle) (d:ZMod n) : ℝ :=
  ∑ j,if j=0∨j+d=0 then 0 else dPair (z (j+d)) (z j)

theorem from_phase_law {m:ℕ} [NeZero (2*m)] {J:Type} [Fintype J]
    (hn:5≤2*m) (hq:sound frequencies (qtag (n:=2*m)))
    (z:J→ZMod (2*m)→Circle) (hz:∀ j,legal lam (z j))
    (w:J→ℝ) (hw:∀ j,0≤w j) (hw1:∑ j,w j=1) (δ:ℝ) (hδ:0<δ)
    (hmean:∀ d:ZMod (2*m),d≠0→∑ j,w j*punctured (z j) d=if d.val%2=0 then -δ else 0)
    (B:ℝ) (hB:0≤B) : lateLaw (2*m) B := by
  classical
  choose Z hZ hproj using fun j=>exists_lift (z j) (hz j)
  let K:=J×Bool
  let u:K→ClockPhase (2*m) := fun a=>atom (Z a.1) (hZ a.1) hq a.2
  let v:K→ℝ := fun a=>w a.1/2
  have hv:∀ a,0≤v a := fun a=>div_nonneg (hw a.1) (by norm_num)
  have hv1:∑ a,v a=1 := by
    simp only [K,Fintype.sum_prod_type,Fintype.sum_bool,v]
    simp_rw [show ∀ x:ℝ,x/2+x/2=x by intro x; ring]
    exact hw1
  let M : ZMod (2*m)→ZMod (2*m)→ℂ := fun i j=>∑ a,(v a:ℂ)*coefficients (u a).val i*starRingEnd ℂ (coefficients (u a).val j)
  have hnon (a:K) (i:ZMod (2*m)) (hi:i≠0) : coefficients (u a).val i=(z a.1 i:ℂ) := by
    dsimp [u]; rw [atom_nonzero _ _ _ _ _ hi,hproj]
  have hzero (a:J) : coefficients (u (a,false)).val 0= -coefficients (u (a,true)).val 0 :=
    atom_zero_opposite _ _ _
  have h0 (j:ZMod (2*m)) (hj:j≠0) : M 0 j=0 := by
    unfold M
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro a _
    simp only [Fintype.sum_bool,v,hnon _ _ hj,hzero]
    ring
  have h0' (j:ZMod (2*m)) (hj:j≠0) : M j 0=0 := by
    have h:=congrArg (starRingEnd ℂ) (h0 j hj)
    unfold M at h ⊢
    simp only [map_sum,map_mul,map_zero,Complex.conj_ofReal,Complex.conj_conj] at h
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  have hm (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) :
      M i j=∑ a,(w a:ℂ)*(z a i:ℂ)*starRingEnd ℂ (z a j:ℂ) := by
    unfold M
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    simp [Fintype.sum_bool,v,hnon _ _ hi,hnon _ _ hj]
    ring
  apply negative_even hn hq B hB u v hv hv1 δ hδ
  intro d
  have hrow : (∑ a,v a • readout (u a)) d=∑ j,M (j+d.val) j := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,Complex.real_smul,readout,lags,WheelFourier.corr]
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc]
    rfl
  apply Complex.ext
  · rw [hrow,Complex.re_sum]
    have he (j:ZMod (2*m)) : (M (j+d.val) j).re=
        ∑ a,w a*(if j=0∨j+d.val=0 then 0 else dPair (z a (j+d.val)) (z a j)) := by
      by_cases h:j=0
      · subst j; simp [h0' _ d.property]
      by_cases h':j+d.val=0
      · simp [h,h',h0 j h]
      rw [hm _ _ h' h,Complex.re_sum]
      apply sum_congr rfl
      intro a _
      simp [h,h',dPair,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      ring
    simp_rw [he]
    rw [sum_comm]
    simp_rw [← mul_sum]
    change (∑ a,w a*punctured (z a) d.val) = _
    rw [hmean _ d.property]
    split_ifs <;> simp
  · rw [Finset.sum_apply,Complex.im_sum]
    have him (a:K) : ((v a • readout (u a) : Lags (2*m)) d).im=0 := by
      simp only [Pi.smul_apply,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      have he := WheelLagRank.corr_real (coefficients (u a).val)
        (WheelLagRank.coefficients_reflection _ (u a).property.1) d.val
      change (readout (u a) d).im=0 at he
      rw [he]; ring
    simp_rw [him]
    split_ifs <;> simp

#print axioms from_phase_law
end WheelPuncturedPhase
