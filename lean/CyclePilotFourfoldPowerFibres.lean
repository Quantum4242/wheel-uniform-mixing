import CyclePilotFourfoldPowerTags

/-! Actual prime-power fibre sums of both concrete sector tags. -/
noncomputable section
namespace CyclePilotFourfoldPowerTags
open scoped BigOperators
open Finset CyclePilotBalancedDigits CyclePilotCenteredRank CyclePilotFourfoldTopDigit

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)

theorem lowerVec_fibre (c : ZMod m) (l : ℕ) :
    lowerVec (c+((q*l:ℕ):ZMod m))=lowerVec c := by
  unfold lowerVec
  rw [lower_fibre p_pos q_pos]

/-- A fibre runs through each ordinary top digit once, even when its
starting point is not the chosen residue representative. -/
theorem sum_upper_fibre {B : Type*} [AddCommMonoid B] (c : ZMod m) (F : ℕ→B) :
    ∑ l : Fin p,F (upper (c+((q*l.val:ℕ):ZMod m))) =
      ∑ u : ZMod p,F u.val := by
  classical
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv.trans
      (Equiv.addRight ((upper c:ℕ):ZMod p))
  apply Fintype.sum_equiv e
  intro l
  congr 1
  rw [upper_fibre p_pos q_pos]
  have hv : (ZMod.finEquiv p l : ZMod p)=(l.val:ℕ) := by
    rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv p) l)]
    rfl
  change (upper c+l.val)%p=((ZMod.finEquiv p l)+(upper c:ZMod p)).val
  rw [hv,← Nat.cast_add,ZMod.val_natCast,Nat.add_comm]

theorem sum_centered_digit (h : ℕ) :
    ∑ u : ZMod (2*h+1),((u.val:ℤ)-(h:ℤ))=0 := by
  classical
  let n := 2*h+1
  let e : ZMod n ≃ ZMod n := (Equiv.neg _).trans (Equiv.addRight (-1))
  have he (u : ZMod n) : (e u).val=n-1-u.val := by
    have hu := ZMod.val_lt u
    have hcast : ((n-1-u.val:ℕ):ZMod n)= -u-1 := by
      rw [Nat.cast_sub (by omega : u.val≤n-1),
        Nat.cast_sub (by omega : 1≤n),ZMod.natCast_self,ZMod.natCast_zmod_val]
      push_cast
      ring
    change (-u+(-1:ZMod n)).val=_
    rw [← sub_eq_add_neg,← hcast,ZMod.val_natCast_of_lt (by omega)]
  have hh := Fintype.sum_equiv e (fun u : ZMod n => (u.val:ℤ)-h)
    (fun u : ZMod n => -((u.val:ℤ)-h)) (by intro u; rw [he]; have := ZMod.val_lt u; dsimp [n] at *; omega)
  rw [sum_neg_distrib] at hh
  change (∑ u : ZMod n, ((u.val:ℤ)-(h:ℤ)))=0
  linarith

theorem upperInt_fibre_sum (c : ZMod m) :
    ∑ l : Fin p,upperInt (c+((q*l.val:ℕ):ZMod m))=0 := by
  unfold upperInt
  rw [sum_upper_fibre c (fun r => (r:ℤ)-h)]
  exact sum_centered_digit h

theorem upperTag_fibre_sum (c : ZMod m) :
    ∑ l : Fin p,upperTag (c+((q*l.val:ℕ):ZMod m))=0 := by
  have hh := congrArg (fun z : ℤ => (z:ZMod p)) (upperInt_fibre_sum c)
  simpa [upperTag,Int.cast_sum] using hh

theorem topLabel_fibre_sum (hh : 0<h) (c : ZMod m) :
    ∑ l : Fin p,topLabel (upperTag (c+((q*l.val:ℕ):ZMod m)))=0 := by
  unfold upperTag upperInt
  rw [sum_upper_fibre c (fun r => topLabel (((r:ℤ)-h:ℤ):ZMod p))]
  have hs : ∑ u : ZMod p,topLabel (((u.val:ℤ)-h:ℤ):ZMod p) =
      ∑ u : ZMod p, topLabel u := by
    apply Fintype.sum_equiv (Equiv.addRight (-(h:ZMod p)))
    intro u
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val,sub_eq_add_neg]
    rfl
  rw [hs,topLabel_sum h hh]

theorem sineTag_fibre_sum (c : ZMod m) :
    ∑ l : Fin p,sineTag (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [sineTag,Prod.fst_sum,lowerVec_fibre,sum_const,Finset.card_univ,Fintype.card_fin,Prod.fst_zero]
    exact digit_exponent h k _
  · simp only [sineTag,Prod.snd_sum,Prod.snd_zero]
    exact upperTag_fibre_sum c

theorem cosineTag_fibre_sum (hh : 0<h) (c : ZMod m) :
    ∑ l : Fin p,cosineTag (c+((q*l.val:ℕ):ZMod m))=0 := by
  classical
  have hu : ∑ l : Fin p,((upperInt (c+((q*l.val:ℕ):ZMod m)):ℤ):ZMod K)=0 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod K)) (upperInt_fibre_sum c)
    simpa [Int.cast_sum] using hh
  unfold cosineTag
  simp_rw [lower_fibre p_pos q_pos,lowerVec_fibre]
  by_cases h0 : lower c=(q-1)/2
  · simp only [h0,if_true]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum,Prod.snd_zero]
      exact topLabel_fibre_sum hh c
  · by_cases hl : (q-1)/2<lower c
    · simp only [h0,if_false,hl,if_true]
      apply Prod.ext
      · simp only [Prod.fst_sum,Prod.fst_zero,sum_const,Finset.card_univ,Fintype.card_fin]
        exact digit_exponent h k _
      · simpa only [Prod.snd_sum,Prod.snd_zero] using hu
    · simp only [h0,if_false,hl]
      apply Prod.ext
      · simp only [Prod.fst_sum,Prod.fst_zero,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_neg]
        rw [digit_exponent h k _]
      · simp only [Prod.snd_sum,Prod.snd_zero,sum_neg_distrib,hu,neg_zero]

#print axioms sum_upper_fibre
#print axioms upperInt_fibre_sum
#print axioms sineTag_fibre_sum
#print axioms cosineTag_fibre_sum
end CyclePilotFourfoldPowerTags
