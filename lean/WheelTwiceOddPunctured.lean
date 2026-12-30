import WheelPuncturedPhase
import WheelTwiceOddPrime
import CyclePilotTwiceOddPhase

noncomputable section
namespace WheelTwiceOddPunctured
open scoped BigOperators
open Finset CyclePilotTwiceOddPhase CyclePilotTwiceOddCoordinates CyclePilotDoubleOddSpectrum
open CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotCorrelation CyclePilotHaarReadout
open WheelOddFamilies WheelPuncturedPhase
set_option maxHeartbeats 1200000
variable {m:ℕ} [NeZero m] [NeZero (2*m)]

def diffP (z:ZMod m→Circle) (h:ZMod m) : ℝ := diffRow z h-dPair (z h) (z 0)
def sumP (z:ZMod m→Circle) (h:ZMod m) : ℝ := sumRow z h-sPair (z h) (z 0)

private theorem odd_zero : oddPart (0:ZMod (2*m)) = (0:ZMod m) := by simp [oddPart,oddPartNat]
private theorem odd_neg (ho:Odd m) (d:ZMod (2*m)) : oddPart (-d)= -oddPart d := by
  have h:=oddPart_add ho (-d) d
  rw [neg_add_cancel,odd_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Exact punctured correlation identity, obtained from the previously
certified signed-sheet row formula by deleting only the two hub terms. -/
theorem row (z:ZMod m→Circle) (ho:Odd m) (hr:∀ j,z (-j)=z j)
    (d:ZMod (2*m)) (hd:d≠0) :
    punctured (signedAtom z) d=if d.val%2=0 then 2*diffP z (oddPart d) else 2*sumP z (oddPart d) := by
  classical
  let F : ZMod (2*m)→ℝ := fun j=>dPair (signedAtom z (j+d)) (signedAtom z j)
  have hf (j:ZMod (2*m)) : (if j=0∨j+d=0 then 0 else F j)=
      F j-(if j=0 then F 0 else 0)-(if j= -d then F (-d) else 0) := by
    by_cases hj:j=0
    · subst j; simp [hd]
    by_cases hk:j= -d
    · subst j; simp [hd]
    have h0:j+d≠0 := fun h=>hk (eq_neg_of_add_eq_zero_left h)
    simp [hj,hk,h0]
  unfold punctured
  change (∑ j,if j=0∨j+d=0 then 0 else F j)=_
  simp_rw [hf,sum_sub_distrib]
  simp only [sum_ite_eq',mem_univ,if_true]
  have hrow : ∑ j,F j=if d.val%2=0 then 2*diffRow z (oddPart d) else 2*sumRow z (oddPart d) := signedRow z ho d
  have h0 : F 0=if d.val%2=0 then dPair (z (oddPart d)) (z 0) else sPair (z (oddPart d)) (z 0) := by
    unfold F
    rw [signedPair_shift z ho,odd_zero,zero_add]
  have h1 : F (-d)=F 0 := by
    unfold F
    rw [signedPair_shift z ho,signedPair_shift z ho,odd_zero,zero_add,odd_neg ho,neg_add_cancel,hr]
    split_ifs <;> simp [dPair_sym,sPair,mul_comm]
  rw [hrow,h1,h0]
  split_ifs <;> simp [diffP,sumP] <;> ring

theorem signed_legal {J:Type} [Fintype J] (ho:Odd m) (z:J→ZMod m→Circle)
    (hz:∀ j,legal lam (z j)) (j:J) : legal lam (signedAtom (z j)) := by
  have hs:=signedLabelSound ho z hz
  have he : labels (fun j=>signedAtom (z j))=signedLabel z := by
    funext x
    apply Additive.toMul.injective
    funext k
    unfold labels signedLabel signedAtom paritySign
    by_cases h:x.val%2=0 <;> simp [h,labels]
  intro w hw
  have h := congrArg (fun x:Additive (J→Circle)=>x.toMul j) (hs w hw)
  rw [← he,tag_at] at h
  exact h

theorem transfer {J:Type} [Fintype J] (hm:3≤m) (ho:Odd m)
    (z:J→ZMod m→Circle) (hz:∀ j,legal lam (z j)) (hr:∀ a j,z a (-j)=z a j)
    (w:J→ℝ) (hw:∀ j,0≤w j) (hw1:∑ j,w j=1) (δ:ℝ) (hδ:0<δ)
    (hD:∀ h:ZMod m,h≠0→∑ a,w a*diffP (z a) h= -δ)
    (hS:∀ h:ZMod m,∑ a,w a*sumP (z a) h=0)
    (B:ℝ) (hB:0≤B) : lateLaw (2*m) B := by
  have hq:=WheelClockArithmetic.clock_sound (n:=2*m) (WheelTwiceOddPrime.nonsquare ho)
  apply from_phase_law (by omega) hq (fun j=>signedAtom (z j)) (signed_legal ho z hz) w hw hw1 (2*δ) (by positivity) _ B hB
  intro d hd
  simp_rw [row _ ho (hr _) d hd]
  by_cases hp:d.val%2=0
  · simp only [hp,ite_true,mul_left_comm _ (2:ℝ),← mul_sum]
    rw [hD _ (oddPart_nonzero_of_even ho d hd hp)]
    ring
  · simp only [hp,ite_false,mul_left_comm _ (2:ℝ),← mul_sum]
    rw [hS,mul_zero]

#print axioms row
#print axioms transfer
end WheelTwiceOddPunctured
