import CyclePilotEvenPrimeMask
import CyclePilotEightfoldSmall
import CyclePilotEightfoldNarrow
import CyclePilotEightfoldTernary
import CyclePilotResidueIntegerMask
/-! Harmonic odd-modulus marker and signed-injective ordinary row tags
reused by every larger dyadic order. -/
noncomputable section
namespace CyclePilotDyadicMarkers
open scoped BigOperators
open Finset CyclePilotEightfoldSmall CyclePilotEvenRoot
open CyclePilotResidueBlock CyclePilotFourfoldPowerTags CyclePilotEightfoldMasks
open CyclePilotBalancedDigits CyclePilotCenteredRank
variable {h k R : ℕ} [NeZero R]
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "A" => (Fin k→ZMod p)

def marker (c : ZMod m) : ZMod R := (evenPrimeMask (upperTag c):ℤ)
theorem marker_reflect (c : ZMod m) : marker (R:=R) (-c)=marker c := by
  simp [marker,upperTag_reflect,evenPrimeMask_reflect]
theorem marker_unit (ho : Odd R) (c : ZMod m) : IsUnit (marker (R:=R) c) :=
  signed_power_two_unit ho _ (evenPrimeMask_signed _)
theorem marker_fibre (hp : 3≤p) (c : ZMod m) :
    ∑ l : Fin p,marker (R:=R) (c+((q*l.val:ℕ):ZMod m))=0 := by
  unfold marker
  rw [upper_sum (fun a => (evenPrimeMask a : ZMod R))]
  have he := congrArg (fun z : ℤ => (z:ZMod R)) (evenPrimeMask_sum hp (show Odd p from ⟨h,by ring⟩))
  simpa [Int.cast_sum] using he
theorem marker_product_fibre (hp : 3≤p) (j : ℕ) (c : ZMod m) :
    ∑ l : Fin p,(j:ZMod R)*marker (R:=R) (c+((q*l.val:ℕ):ZMod m))=0 := by
  rw [← mul_sum,marker_fibre hp,mul_zero]
theorem marker_product_reflected_fibre (hp : 3≤p) (j : ℕ) (c : ZMod m) :
    ∑ l : Fin p,(j:ZMod R)*marker (R:=R) (-(c+((q*l.val:ℕ):ZMod m)))=0 := by
  simp_rw [marker_reflect]
  exact marker_product_fibre hp j c
theorem marker_product_injective (ho : Odd R) (i j : ℕ) (hi : i<R) (hj : j<R) (c : ZMod m)
    (he : (i:ZMod R)*marker c=(j:ZMod R)*marker c) : i=j := by
  have hh : (i:ZMod R)=(j:ZMod R) := (marker_unit ho c).mul_right_cancel he
  have hv := congrArg ZMod.val hh
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using hv
theorem marker_product_nonzero (ho : Odd R) (i : ℕ) (hi : 0 < i) (hiR : i < R) (c : ZMod m) :
    (i:ZMod R)*marker (R:=R) c≠0 := by
  intro he
  have h0 := marker_product_injective ho i 0 hiR (NeZero.pos R) c (by simpa using he)
  omega

variable {B : Type*} [AddCommGroup B] (T : Top h B)
def regular (c : ZMod m) : A×B := (lowerVec c,T.U (upperTag c))

theorem regular_inj : Function.Injective (regular (k:=k) T) := by
  intro c d he
  exact lower_upper_injective
    (lowerVec_injective c d (congrArg Prod.fst he))
    (upperTag_injective c d (T.U_inj (congrArg Prod.snd he)))

theorem regular_ne_neg (hn : ∀ a b,T.U a≠ -T.U b) (c d : ZMod m) :
    regular T c≠ -regular T d := by
  intro he
  exact hn _ _ (congrArg Prod.snd he)

theorem regular_nonzero (hn : ∀ a b,T.U a≠ -T.U b) (c : ZMod m) :
    regular T c≠0 := by
  intro he
  exact regular_ne_neg T hn c c (by simp [he])

theorem regular_fibre (c : ZMod m) :
    ∑ l : Fin p,regular T (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [regular,Prod.fst_sum,Prod.fst_zero,lowerVec_fibre,sum_const,Finset.card_univ,Fintype.card_fin]
    exact digit_exponent h k _
  · simp only [regular,Prod.snd_sum,Prod.snd_zero]
    rw [upper_sum,T.U_sum]
theorem regular_reflected_fibre (c : ZMod m) :
    ∑ l : Fin p,regular T (-(c+((q*l.val:ℕ):ZMod m)))=0 := by
  apply Prod.ext
  · simp only [regular,Prod.fst_sum,Prod.fst_zero,lowerVec_reflect,lowerVec_fibre,sum_const,Finset.card_univ,Fintype.card_fin,sum_neg_distrib]
    rw [digit_exponent]
  · simp only [regular,Prod.snd_sum,Prod.snd_zero,upperTag_reflect]
    rw [upper_sum (fun a => T.U (-a))]
    rw [← T.U_sum]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (by intro a; rfl)

theorem narrow_U_ne_neg (hp : Nat.Prime p) (hh : 2≤h) (x y : ZMod p) :
    (CyclePilotEightfoldNarrow.top hp hh).U x≠ -(CyclePilotEightfoldNarrow.top hp hh).U y := by
  intro he
  change (x,mask x)= -(y,mask y) at he
  have hf : x= -y := congrArg Prod.fst he
  have hs : mask x= -mask y := congrArg Prod.snd he
  rw [hf,mask_reflect] at hs
  exact mask_not_neg y hs

theorem ternary_U_ne_neg (x y : ZMod 3) :
    CyclePilotEightfoldTernary.top.U x≠ -CyclePilotEightfoldTernary.top.U y := by
  exact (by decide : ∀ x y : ZMod 3,
    CyclePilotEightfoldTernary.U x≠ -CyclePilotEightfoldTernary.U y) x y

#print axioms marker_fibre
#print axioms marker_product_injective
#print axioms regular_reflected_fibre
#print axioms narrow_U_ne_neg
#print axioms ternary_U_ne_neg
end CyclePilotDyadicMarkers
