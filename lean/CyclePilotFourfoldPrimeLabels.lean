import CyclePilotFourfoldCosine
import CyclePilotRealIff

/-! Concrete CRT-coordinate labels for the fourfold cycles of odd prime
order. The row sign realizes the half-turn, while the sine and cosine
root-fibre labels are independent parity coordinates. -/
noncomputable section
namespace CyclePilotFourfoldPrimeLabels
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine CyclePilotProjection
open CyclePilotCharacterWindow

variable {h : ℕ}
local notation "p" => (2*h+1)
local notation "K" => (topSize h)
local notation "N" => (4*p)

def crt (h : ℕ) : ZMod (4*(2*h+1)) ≃+* ZMod 4 × ZMod (2*h+1) :=
  ZMod.chineseRemainder ((show Odd (2*h+1) from ⟨h,by ring⟩).coprime_two_left.pow_left 2)

def row (x : ZMod N) : ZMod 4 := (crt h x).1
def col (x : ZMod N) : ZMod p := (crt h x).2

def tag (r : ZMod 4) (c : ZMod p) : ZMod K × ZMod p :=
  if r=0 then (cosineLabel c,0)
  else if r=2 then (-cosineLabel c,0)
  else if r=1 then (0,c) else (0,-c)

def label (x : ZMod N) : ZMod K × ZMod p := tag (row x) (col x)

@[simp] theorem row_ne_01 : (0:ZMod 4)≠1 := by decide
@[simp] theorem row_ne_02 : (0:ZMod 4)≠2 := by decide
@[simp] theorem row_ne_03 : (0:ZMod 4)≠3 := by decide
@[simp] theorem row_ne_10 : (1:ZMod 4)≠0 := by decide
@[simp] theorem row_ne_12 : (1:ZMod 4)≠2 := by decide
@[simp] theorem row_ne_13 : (1:ZMod 4)≠3 := by decide
@[simp] theorem row_ne_20 : (2:ZMod 4)≠0 := by decide
@[simp] theorem row_ne_21 : (2:ZMod 4)≠1 := by decide
@[simp] theorem row_ne_23 : (2:ZMod 4)≠3 := by decide
@[simp] theorem row_ne_30 : (3:ZMod 4)≠0 := by decide
@[simp] theorem row_ne_31 : (3:ZMod 4)≠1 := by decide
@[simp] theorem row_ne_32 : (3:ZMod 4)≠2 := by decide
@[simp] theorem row_neg_0 : -(0:ZMod 4)=0 := by decide
@[simp] theorem row_half_0 : (0:ZMod 4)+2=2 := by decide
@[simp] theorem row_val_0 : (0:ZMod 4).val=0 := by rfl
@[simp] theorem row_neg_1 : -(1:ZMod 4)=3 := by decide
@[simp] theorem row_half_1 : (1:ZMod 4)+2=3 := by decide
@[simp] theorem row_val_1 : (1:ZMod 4).val=1 := by rfl
@[simp] theorem row_neg_2 : -(2:ZMod 4)=2 := by decide
@[simp] theorem row_half_2 : (2:ZMod 4)+2=0 := by decide
@[simp] theorem row_val_2 : (2:ZMod 4).val=2 := by rfl
@[simp] theorem row_neg_3 : -(3:ZMod 4)=1 := by decide
@[simp] theorem row_half_3 : (3:ZMod 4)+2=1 := by decide
@[simp] theorem row_val_3 : (3:ZMod 4).val=3 := by rfl

theorem row_cases (r : ZMod 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by
  have hv := ZMod.val_lt r
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 := by omega
  rcases hr with hr|hr|hr|hr
  · left; rw [← ZMod.natCast_zmod_val r,hr]; rfl
  · right; left; rw [← ZMod.natCast_zmod_val r,hr]; rfl
  · right;right;left; rw [← ZMod.natCast_zmod_val r,hr]; rfl
  · right;right;right; rw [← ZMod.natCast_zmod_val r,hr]; rfl

theorem tag_reflection (r : ZMod 4) (c : ZMod p) : tag (-r) (-c)=tag r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl <;> simp [tag,cosineLabel_reflect]

theorem tag_half (r : ZMod 4) (c : ZMod p) : tag (r+2) c = -tag r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl <;> simp [tag]

theorem row_natCast (j : ℕ) : row (j:ZMod N)=(j:ZMod 4) := by
  unfold row
  rw [map_natCast]
  rfl

theorem col_natCast (j : ℕ) : col (j:ZMod N)=(j:ZMod p) := by
  unfold col
  rw [map_natCast]
  rfl

theorem row_add (x y : ZMod N) : row (x+y)=row x+row y := by
  unfold row
  rw [map_add]
  rfl

theorem col_add (x y : ZMod N) : col (x+y)=col x+col y := by
  unfold col
  rw [map_add]
  rfl

theorem row_neg (x : ZMod N) : row (-x)=-row x := by
  unfold row
  rw [map_neg]
  rfl

theorem col_neg (x : ZMod N) : col (-x)=-col x := by
  unfold col
  rw [map_neg]
  rfl

theorem row_half : row ((2*p:ℕ):ZMod N)=2 := by
  rw [row_natCast]
  have hh : (2*p:ℕ)=4*h+2 := by ring
  rw [hh,Nat.cast_add,Nat.cast_mul]
  change (4:ZMod 4)*(h:ZMod 4)+2=2
  rw [show (4:ZMod 4)=0 by decide,zero_mul,zero_add]

theorem col_half : col ((2*p:ℕ):ZMod N)=0 := by
  rw [col_natCast,Nat.cast_mul,ZMod.natCast_self,mul_zero]

theorem label_reflect (x : ZMod N) : label (-x)=label x := by
  unfold label
  rw [row_neg,col_neg,tag_reflection]

theorem label_half (x : ZMod N) : label (x+((2*p:ℕ):ZMod N))=-label x := by
  unfold label
  rw [row_add,col_add,row_half,col_half,add_zero,tag_half]

theorem rows_even (x : ZMod N) : x.val%2=0 ↔ row x=0 ∨ row x=2 := by
  have hr : row x=(x.val:ZMod 4) := by
    calc
      row x = row ((x.val:ℕ):ZMod N) := congrArg row (ZMod.natCast_zmod_val x).symm
      _ = _ := row_natCast _
  have hv : (row x).val=x.val%4 := by rw [hr,ZMod.val_natCast]
  have hp : x.val%2=(row x).val%2 := by
    rw [hv]
    have hh := Nat.mod_add_div x.val 4
    omega
  rw [hp]
  generalize row x=r
  rcases row_cases r with rfl|rfl|rfl|rfl <;> simp

theorem label_sector (x : ZMod N) :
    if x.val%2=0 then (label x).2=0 else (label x).1=0 := by
  by_cases he : x.val%2=0
  · rw [if_pos he]
    rcases (rows_even x).mp he with hr|hr <;> simp [label,tag,hr]
  · rw [if_neg he]
    have hn : ¬(row x=0 ∨ row x=2) := fun h => he ((rows_even x).mpr h)
    have hr : row x=1 ∨ row x=3 := by
      generalize row x=r at hn ⊢
      rcases row_cases r with rfl|rfl|rfl|rfl <;> simp_all
    rcases hr with hr|hr <;> norm_num [label,tag,hr]

theorem cos_nonzero (c : ZMod p) : cosineLabel c≠0 := by
  simpa [cosineLabel] using signed_ordinal_nonzero h (representative c)
    (representative_le h c) 1 (Or.inl rfl)

theorem tag_zero (r : ZMod 4) (c : ZMod p) :
    tag r c=0 ↔ (r=1 ∨ r=3) ∧ c=0 := by
  rcases row_cases r with rfl|rfl|rfl|rfl <;> simp [tag,Prod.ext_iff,cos_nonzero]

theorem tag_eq_even (r s : ZMod 4) (c d : ZMod p)
    (hr : r=0 ∨ r=2) (hs : s=0 ∨ s=2) (he : tag r c=tag s d) :
    r=s ∧ (c=d ∨ c=-d) := by
  have hc := representative_le h c
  have hd := representative_le h d
  have ht (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
      (he : ((a*ordinal h (representative c):ℤ):ZMod K)=
           ((b*ordinal h (representative d):ℤ):ZMod K)) : (c=d ∨ c=-d) ∧ a=b := by
    obtain ⟨hh,hab⟩ := signed_ordinal_eq h hc hd a b ha hb he
    exact ⟨representative_eq_reflect_pair c d hh,hab⟩
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  · refine ⟨rfl,(ht 1 1 (Or.inl rfl) (Or.inl rfl) ?_).1⟩
    simpa [tag,cosineLabel] using congrArg Prod.fst he
  · have hh := (ht 1 (-1) (Or.inl rfl) (Or.inr rfl) (by
      simpa [tag,cosineLabel] using congrArg Prod.fst he)).2
    omega
  · have hh := (ht (-1) 1 (Or.inr rfl) (Or.inl rfl) (by
      simpa [tag,cosineLabel] using congrArg Prod.fst he)).2
    omega
  · refine ⟨rfl,(ht (-1) (-1) (Or.inr rfl) (Or.inr rfl) ?_).1⟩
    simpa [tag,cosineLabel] using congrArg Prod.fst he

theorem tag_eq_odd (r s : ZMod 4) (c d : ZMod p)
    (hr : r=1 ∨ r=3) (hs : s=1 ∨ s=3) (he : tag r c=tag s d) :
    (r=s ∧ c=d) ∨ (r=-s ∧ c=-d) := by
  have hh := congrArg Prod.snd he
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num [tag] at hh ⊢
  all_goals simp_all
  all_goals linear_combination -hh

theorem label_same_parity (x y : ZMod N) (hp : x.val%2=y.val%2)
    (he : label x=label y) : lam x=lam y := by
  have ht : tag (row x) (col x)=tag (row y) (col y) := he
  have hEq (hr : row x=row y) (hc : col x=col y) : x=y :=
    (crt h).injective (Prod.ext hr hc)
  have hNeg (hr : row x= -row y) (hc : col x= -col y) : x=-y := by
    apply (crt h).injective
    apply Prod.ext
    · exact hr.trans (row_neg y).symm
    · exact hc.trans (col_neg y).symm
  apply (lam_eq_iff _ _).mpr
  by_cases hx : x.val%2=0
  · have hy : y.val%2=0 := hp.symm.trans hx
    have hrx := (rows_even x).mp hx
    obtain ⟨hr,hc⟩ := tag_eq_even (row x) (row y) (col x) (col y) hrx ((rows_even y).mp hy) ht
    rcases hc with hc|hc
    · exact Or.inl (hEq hr hc)
    · right
      apply hNeg _ hc
      rcases hrx with hrx|hrx <;> rw [← hr,hrx] <;> decide
  · have hy : y.val%2≠0 := fun he => hx (hp.trans he)
    have hodd (z : ZMod N) (h : z.val%2≠0) : row z=1 ∨ row z=3 := by
      have hn : ¬(row z=0 ∨ row z=2) := fun he => h ((rows_even z).mpr he)
      generalize row z=r at hn ⊢
      rcases row_cases r with rfl|rfl|rfl|rfl <;> simp_all
    rcases tag_eq_odd _ _ _ _ (hodd x hx) (hodd y hy) ht with hh|hh
    · exact Or.inl (hEq hh.1 hh.2)
    · exact Or.inr (hNeg hh.1 hh.2)

#print axioms label_reflect
#print axioms label_half
#print axioms rows_even
#print axioms label_sector
#print axioms tag_zero
#print axioms label_same_parity
end CyclePilotFourfoldPrimeLabels
