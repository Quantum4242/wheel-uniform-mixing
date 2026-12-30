import WheelPuncturedLaw
import CyclePilotCoreScalarBucket

noncomputable section
namespace WheelPuncturedTwirl
open scoped BigOperators ComplexConjugate
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate AddChar
variable {N Q:ℕ} [NeZero N] [NeZero Q]
variable {J C:Type} [Fintype J] [Fintype C] [Nonempty C]

def punctRow (K:ZMod Q→ZMod Q→ℤ) (t:ZMod N→ZMod Q) (h:ZMod N) : ℤ :=
  kernelRow K t h-K (t h) (t 0)

def weightedPunct (K:ZMod Q→ZMod Q→ℤ) (t:J→ZMod N→ZMod Q) (W:J→ℤ) (h:ZMod N) : ℤ :=
  ∑ a,W a*punctRow K (t a) h

theorem weightedPunct_eq (K:ZMod Q→ZMod Q→ℤ) (t:J→ZMod N→ZMod Q) (W:J→ℤ) (h:ZMod N) :
    weightedPunct K t W h=weightedRow K t W h-∑ a,W a*K (t a h) (t a 0) := by
  simp [weightedPunct,punctRow,weightedRow,mul_sub,sum_sub_distrib]

theorem orbitPoint (s:C→ZMod Q) (t:J→ZMod N→ZMod Q) (W:J→ℤ)
    (L scale:ℤ) (hL:0<L) (hscale:0<scale)
    (k:ZMod Q→ZMod Q→ZMod Q) (K:ZMod Q→ZMod Q→ℤ)
    (hspec:∀ x y,∑ c,ZMod.stdAddChar (s c*k x y)=(Fintype.card C:ℂ)*(K x y:ℂ)/(scale:ℂ))
    (h:ZMod N) :
    (∑ a:TwirlIndex N J C,(twirlWeight W L a:ℂ)*ZMod.stdAddChar
      (s a.2.2*k (t a.1 ((a.2.1:ZMod N)*h)) (t a.1 0))) =
      (orbitSum (fun d=>∑ a,W a*K (t a d) (t a 0)) h:ℂ)/
        ((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ)) := by
  rw [twirl_expectation]
  simp_rw [←mul_sum,hspec]
  unfold orbitSum
  push_cast
  have he : (∑ a:J,∑ u:UnitIndex N,(W a:ℂ)*((Fintype.card C:ℂ)*(K (t a ((u:ZMod N)*h)) (t a 0):ℂ)/(scale:ℂ)))=
      ((Fintype.card C:ℂ)/(scale:ℂ))*(∑ u:UnitIndex N,∑ a:J,(W a:ℂ)*(K (t a ((u:ZMod N)*h)) (t a 0):ℂ)) := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  simp_rw [mul_sum]
  rw [he]
  have hU : (Fintype.card (UnitIndex N):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hC : (Fintype.card C:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hs : (scale:ℂ)≠0 := by exact_mod_cast hscale.ne'
  field_simp

theorem punctDiff (s:C→ZMod Q) (t:J→ZMod N→ZMod Q) (W:J→ℤ)
    (L scale:ℤ) (hL:0<L) (hscale:0<scale)
    (K:ZMod Q→ZMod Q→ℤ)
    (hspec:∀ x y,∑ c,ZMod.stdAddChar (s c*(x-y))=(Fintype.card C:ℂ)*(K x y:ℂ)/(scale:ℂ))
    (h:ZMod N) :
    (∑ a:TwirlIndex N J C,(twirlWeight W L a:ℂ)*WheelPuncturedLaw.D (twirlPhase s t a) h)=
      (orbitSum (weightedPunct K t W) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ)) := by
  unfold WheelPuncturedLaw.D
  simp_rw [mul_sub,sum_sub_distrib]
  rw [twirl_diff s t W L scale hL hscale K hspec]
  simp_rw [phaseDiffChar,mul_zero]
  rw [orbitPoint s t W L scale hL hscale (fun x y=>x-y) K hspec]
  rw [show weightedPunct K t W = fun d=>weightedRow K t W d-∑ a,W a*K (t a d) (t a 0) from funext (weightedPunct_eq K t W)]
  unfold orbitSum
  push_cast
  rw [sum_sub_distrib,sub_div]

theorem punctSum (s:C→ZMod Q) (t:J→ZMod N→ZMod Q) (W:J→ℤ)
    (L scale:ℤ) (hL:0<L) (hscale:0<scale)
    (K:ZMod Q→ZMod Q→ℤ)
    (hspec:∀ x y,∑ c,ZMod.stdAddChar (s c*(x+y))=(Fintype.card C:ℂ)*(K x y:ℂ)/(scale:ℂ))
    (h:ZMod N) :
    (∑ a:TwirlIndex N J C,(twirlWeight W L a:ℂ)*WheelPuncturedLaw.S (twirlPhase s t a) h)=
      (orbitSum (weightedPunct K t W) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ)) := by
  unfold WheelPuncturedLaw.S
  simp_rw [mul_sub,sum_sub_distrib]
  rw [twirl_sum s t W L scale hL hscale K hspec]
  simp_rw [phaseSumChar,mul_zero]
  rw [orbitPoint s t W L scale hL hscale (fun x y=>x+y) K hspec]
  rw [show weightedPunct K t W = fun d=>weightedRow K t W d-∑ a,W a*K (t a d) (t a 0) from funext (weightedPunct_eq K t W)]
  unfold orbitSum
  push_cast
  rw [sum_sub_distrib,sub_div]

#print axioms punctDiff
#print axioms punctSum
end WheelPuncturedTwirl
