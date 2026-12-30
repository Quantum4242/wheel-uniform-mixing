import CyclePilotFourfoldPowerPhysicalFibres

/-! Nonzero reflection-even mod-three fibre mask and the enlarged sine
tag used to distinguish noncentral/cosine/sine classes at dyadic order 8. -/
noncomputable section
namespace CyclePilotEightfoldMasks
open scoped BigOperators
open Finset CyclePilotBalancedDigits CyclePilotCenteredRank CyclePilotFourfoldTopDigit
open CyclePilotFourfoldPowerTags

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)

def mask (c : ZMod p) : ZMod 3 :=
    if p%3=1 then (if c=1 ∨ c=-1 then -1 else 1)
    else if p%3=2 then (if c=0 then -1 else 1) else 1

theorem mask_reflect (c : ZMod p) : mask (-c)=mask c := by
  unfold mask
  have he : (-c=1 ∨ -c=-1) ↔ (c=1 ∨ c=-1) := by
    rw [neg_eq_iff_eq_neg,neg_eq_iff_eq_neg,neg_neg,or_comm]
  simp only [he,neg_eq_zero]

theorem mask_unit (c : ZMod p) : mask c=1 ∨ mask c=-1 := by
  unfold mask
  split_ifs <;> simp

theorem mask_nonzero (c : ZMod p) : mask c≠0 := by
  rcases mask_unit c with h|h <;> rw [h] <;> decide

theorem mask_not_neg (c : ZMod p) : mask c≠ -mask c := by
  rcases mask_unit c with h|h <;> rw [h] <;> decide

theorem mask_sum (hp3 : 3≤p) : ∑ c : ZMod p,mask c=0 := by
  classical
  have hp : 0<p := by omega
  have hne : (1:ZMod p)≠ -1 := by
    intro he
    have hz : (2:ZMod p)=0 := by linear_combination he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have ht (c : ZMod p) :
      (if c=1 ∨ c=-1 then (-1:ZMod 3) else 1) =
        1-(if c=1 then 2 else 0)-(if c=-1 then 2 else 0) := by
    by_cases hc : c=1
    · have hd : c≠ -1 := by simpa [hc] using hne
      simp [hc,hd,hne]
      decide
    · by_cases hc' : c=-1 <;> simp [hc,hc',Ne.symm hne] <;> decide
  by_cases h1 : p%3=1
  · simp only [mask,if_pos h1,ht,sum_sub_distrib]
    simp [ZMod.card]
    have hz : ((p:ℕ):ZMod 3)=1 := by
      rw [← ZMod.natCast_mod p 3,h1]
      norm_num
    push_cast at hz
    rw [hz]
    decide
  · by_cases h2 : p%3=2
    · simp only [mask,if_neg h1,if_pos h2]
      have ht' (c : ZMod p) : (if c=0 then (-1:ZMod 3) else 1) = 1-(if c=0 then 2 else 0) := by
        split_ifs <;> decide
      simp_rw [ht',sum_sub_distrib]
      simp [ZMod.card]
      have hz : ((p:ℕ):ZMod 3)=2 := by
        rw [← ZMod.natCast_mod p 3,h2]
        norm_num
      push_cast at hz
      rw [hz]
      decide
    · simp [mask,h1,h2,ZMod.card]
      have h0 : p%3=0 := by omega
      have hz : ((p:ℕ):ZMod 3)=0 := by rw [← ZMod.natCast_mod p 3,h0]; norm_num
      push_cast at hz
      exact hz

def liftedMask (c : ZMod m) : ZMod 3 := mask (upperTag c)

theorem liftedMask_reflect (c : ZMod m) : liftedMask (-c)=liftedMask c := by
  simp [liftedMask,upperTag_reflect,mask_reflect]

theorem liftedMask_nonzero (c : ZMod m) : liftedMask c≠0 := mask_nonzero _
theorem liftedMask_not_neg (c : ZMod m) : liftedMask c≠ -liftedMask c := mask_not_neg _

theorem liftedMask_fibre (hp3 : 3≤p) (c : ZMod m) :
    ∑ l : Fin p,liftedMask (c+((q*l.val:ℕ):ZMod m))=0 := by
  unfold liftedMask upperTag upperInt
  rw [sum_upper_fibre c (fun r => mask (((r:ℤ)-h:ℤ):ZMod p))]
  have hs : ∑ u : ZMod p,mask (((u.val:ℤ)-h:ℤ):ZMod p) = ∑ u : ZMod p,mask u := by
    apply Fintype.sum_equiv (Equiv.addRight (-(h:ZMod p)))
    intro u
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val,sub_eq_add_neg]
    rfl
  rw [hs,mask_sum hp3]

def sineLarge (c : ZMod m) : A × ZMod K :=
    (lowerVec c,(upperInt c:ℤ))

theorem sineLarge_inj : Function.Injective (sineLarge (h:=h) (k:=k)) := by
  intro x y he
  exact lower_upper_injective
    (lowerVec_injective x y (congrArg Prod.fst he))
    (upperInt_cast_injective x y (congrArg Prod.snd he))

theorem sineLarge_reflect (c : ZMod m) : sineLarge (-c)=-sineLarge c := by
  unfold sineLarge
  rw [lowerVec_reflect,upperInt_reflect,Int.cast_neg]
  rfl

theorem sineLarge_zero : sineLarge (0:ZMod m)=0 := by
  have hh := sineTag_zero (h:=h) (k:=k)
  have h₁ : lowerVec (0:ZMod m)=0 := congrArg Prod.fst hh
  have h₂ : upperTag (0:ZMod m)=0 := congrArg Prod.snd hh
  have he : ((upperInt (0:ZMod m):ℤ):ZMod p)=((0:ℤ):ZMod p) := by
    simpa [upperTag] using h₂
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp he
  have hd : (p:ℤ)∣upperInt (0:ZMod m) := by simpa using Int.modEq_iff_dvd.mp hmod.symm
  have hlt : |upperInt (0:ZMod m)|<(p:ℤ) := by
    have := upper_bound (0:ZMod m)
    unfold upperInt
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
  simp [sineLarge,h₁,hz]

theorem sineLarge_zero_iff (c : ZMod m) : sineLarge c=0 ↔ c=0 := by
  constructor
  · intro he
    exact sineLarge_inj (he.trans sineLarge_zero.symm)
  · rintro rfl
    exact sineLarge_zero

theorem sineLarge_fibre (c : ZMod m) :
    ∑ l : Fin p,sineLarge (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [sineLarge,Prod.fst_sum,Prod.fst_zero,lowerVec_fibre,sum_const,Finset.card_univ,Fintype.card_fin]
    exact digit_exponent h k _
  · simp only [sineLarge,Prod.snd_sum,Prod.snd_zero]
    have hh := congrArg (fun z : ℤ => (z:ZMod K)) (upperInt_fibre_sum c)
    simpa [Int.cast_sum] using hh

#print axioms mask_reflect
#print axioms mask_nonzero
#print axioms mask_not_neg
#print axioms mask_sum
#print axioms liftedMask_fibre
#print axioms sineLarge_inj
#print axioms sineLarge_zero_iff
#print axioms sineLarge_fibre
end CyclePilotEightfoldMasks
