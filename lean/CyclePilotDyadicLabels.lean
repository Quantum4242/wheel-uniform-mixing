import CyclePilotDoublePrimePowerPhase

/-! Explicit signed ordinal labels for the two parity sectors of C_(8b). -/
noncomputable section
namespace CyclePilotDyadicLabels
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotPrimePowerPhysical CyclePilotEvenGapCount CyclePilotDoublePrimePowerPhase

variable {b : ℕ} [NeZero (8*b)]

def ref (b j : ℕ) : ℕ := min j (8*b-j)

def signedOrdinal (b j : ℕ) : ℤ :=
    let r := ref b j
    if r < 2*b then ((r/2 : ℕ):ℤ)+1
    else if r = 2*b then 0 else -(((4*b-r)/2 : ℕ):ℤ)-1

def label (x : ZMod (8*b)) : ZMod (2*b+1) × ZMod 2 :=
    ((signedOrdinal b x.val : ℤ), (x.val%2 : ℕ))

theorem ref_le (j : ℕ) : ref b j ≤ 4*b := by
  unfold ref
  by_cases h : j≤8*b-j
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (by omega)]; omega

theorem ref_parity (j : ℕ) (hj : j < 8*b) : ref b j % 2 = j % 2 := by
  unfold ref
  by_cases h : j≤8*b-j
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]; omega

theorem ref_reflect (j : ℕ) (hj : j < 8*b) :
    ref b (CyclePilotReduction.reflectExponent (8*b) j) = ref b j := by
  unfold ref CyclePilotReduction.reflectExponent
  by_cases h : j=0
  · simp [h]
  · rw [if_neg h, show 8*b-(8*b-j)=j by omega, min_comm]

theorem ordinal_bound (j : ℕ) :
    -(b:ℤ) ≤ signedOrdinal b j ∧ signedOrdinal b j ≤ (b:ℤ) := by
  have hr := ref_le (b:=b) j
  dsimp [signedOrdinal]
  split_ifs <;> omega

theorem half_shift_ordinal (j : ℕ) (hj : j<4*b) :
    signedOrdinal b (j+4*b) = -signedOrdinal b j := by
  have hr₁ : ref b j=j := min_eq_left (by omega)
  have hr₂ : ref b (j+4*b)=4*b-j := by
    unfold ref
    rw [min_eq_right (by omega)]
    omega
  dsimp [signedOrdinal]
  rw [hr₁,hr₂]
  split_ifs <;> omega

theorem ordinal_eq_ref_of_same_parity (j l : ℕ)
    (hj : j<8*b) (hl : l<8*b) (hp : j%2=l%2)
    (he : signedOrdinal b j = signedOrdinal b l) : ref b j = ref b l := by
  have h₁ := ref_le (b:=b) j
  have h₂ := ref_le (b:=b) l
  have h₃ := ref_parity j hj
  have h₄ := ref_parity l hl
  dsimp [signedOrdinal] at he
  split_ifs at he <;> omega

theorem label_reflect (x : ZMod (8*b)) : label (-x)=label x := by
  have hx := ZMod.val_lt x
  unfold label
  rw [val_neg_reflect]
  have hr := ref_reflect x.val hx
  apply Prod.ext
  · simp [signedOrdinal,hr]
  · have hh : CyclePilotReduction.reflectExponent (8*b) x.val % 2=x.val%2 := by
      unfold CyclePilotReduction.reflectExponent
      split_ifs <;> omega
    simp [hh]

theorem label_half_shift (x : ZMod (8*b)) :
    label (x+((4*b:ℕ):ZMod (8*b))) = -label x := by
  have hx := ZMod.val_lt x
  have hhalf : (4*b:ℕ)<8*b := by omega
  have hv : ((4*b:ℕ):ZMod (8*b)).val=4*b := ZMod.val_natCast_of_lt hhalf
  have hval : (x+((4*b:ℕ):ZMod (8*b))).val = if x.val<4*b then x.val+4*b else x.val-4*b := by
    rw [ZMod.val_add,hv]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · have hh : 8*b≤x.val+4*b := by omega
      rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega)]
      omega
  have hs : signedOrdinal b ((x+((4*b:ℕ):ZMod (8*b))).val) = -signedOrdinal b x.val := by
    rw [hval]
    split_ifs with h
    · exact half_shift_ordinal _ h
    · have hh := half_shift_ordinal (b:=b) (x.val-4*b) (by omega)
      rw [show x.val-4*b+4*b=x.val by omega] at hh
      omega
  have hp : (x+((4*b:ℕ):ZMod (8*b))).val % 2 = x.val%2 := by
    rw [hval]
    split_ifs <;> omega
  apply Prod.ext
  · change ((signedOrdinal b (x+((4*b:ℕ):ZMod (8*b))).val : ℤ):ZMod (2*b+1)) = -((signedOrdinal b x.val:ℤ):ZMod (2*b+1))
    rw [hs,Int.cast_neg]
  · simp only [label,Prod.snd_neg,hp]
    have ht : x.val%2=0 ∨ x.val%2=1 := by omega
    rcases ht with ht|ht <;> simp [ht] <;> decide

theorem label_same_parity_eq (x y : ZMod (8*b))
    (hp : x.val%2=y.val%2) (he : (label x).1=(label y).1) : lam x=lam y := by
  have h₁ := ordinal_bound (b:=b) x.val
  have h₂ := ordinal_bound (b:=b) y.val
  have hm := (ZMod.intCast_eq_intCast_iff (signedOrdinal b x.val) (signedOrdinal b y.val) (2*b+1)).mp he
  have hdiv : (2*b+1 : ℤ) ∣ signedOrdinal b x.val-signedOrdinal b y.val := by
    simpa using Int.modEq_iff_dvd.mp hm.symm
  have hdiff : signedOrdinal b x.val-signedOrdinal b y.val=0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdiv
    rw [abs_lt]
    constructor <;> omega
  have he' : signedOrdinal b x.val=signedOrdinal b y.val := sub_eq_zero.mp hdiff
  have hr := ordinal_eq_ref_of_same_parity x.val y.val (ZMod.val_lt _) (ZMod.val_lt _) hp he'
  exact (lam_eq_iff _ _).2 (representative_eq_reflect_pair x y hr)

#print axioms ref_reflect
#print axioms ordinal_bound
#print axioms half_shift_ordinal
#print axioms ordinal_eq_ref_of_same_parity
#print axioms label_reflect
#print axioms label_half_shift
#print axioms label_same_parity_eq
end CyclePilotDyadicLabels
