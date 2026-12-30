import CyclePilotEightfoldPacks
import CyclePilotRealIff

/-! Eightfold physical CRT coordinates and concrete packed label
reflection, half-turn, parity support, zero and signed separation. -/
noncomputable section
namespace CyclePilotEightfoldLabels
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotProjection CyclePilotFourfoldPowerTags CyclePilotEightfoldPacks
open CyclePilotFourfoldTopDigit

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "N" => (8*m)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)
local notation "G" => ((A×ZMod K)×ZMod 3)
local notation "H" => ((A×ZMod p)×ZMod 3)

@[simp] theorem row8_ne_01 : (0:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_02 : (0:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_03 : (0:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_04 : (0:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_05 : (0:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_06 : (0:ZMod 8)≠6 := by decide
@[simp] theorem row8_ne_07 : (0:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_0 : -(0:ZMod 8)=0 := by decide
@[simp] theorem row8_half_0 : (0:ZMod 8)+4=4 := by decide
@[simp] theorem row8_val_0 : (0:ZMod 8).val=0 := by rfl
@[simp] theorem row8_ne_10 : (1:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_12 : (1:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_13 : (1:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_14 : (1:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_15 : (1:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_16 : (1:ZMod 8)≠6 := by decide
@[simp] theorem row8_ne_17 : (1:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_1 : -(1:ZMod 8)=7 := by decide
@[simp] theorem row8_half_1 : (1:ZMod 8)+4=5 := by decide
@[simp] theorem row8_val_1 : (1:ZMod 8).val=1 := by rfl
@[simp] theorem row8_ne_20 : (2:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_21 : (2:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_23 : (2:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_24 : (2:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_25 : (2:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_26 : (2:ZMod 8)≠6 := by decide
@[simp] theorem row8_ne_27 : (2:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_2 : -(2:ZMod 8)=6 := by decide
@[simp] theorem row8_half_2 : (2:ZMod 8)+4=6 := by decide
@[simp] theorem row8_val_2 : (2:ZMod 8).val=2 := by rfl
@[simp] theorem row8_ne_30 : (3:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_31 : (3:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_32 : (3:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_34 : (3:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_35 : (3:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_36 : (3:ZMod 8)≠6 := by decide
@[simp] theorem row8_ne_37 : (3:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_3 : -(3:ZMod 8)=5 := by decide
@[simp] theorem row8_half_3 : (3:ZMod 8)+4=7 := by decide
@[simp] theorem row8_val_3 : (3:ZMod 8).val=3 := by rfl
@[simp] theorem row8_ne_40 : (4:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_41 : (4:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_42 : (4:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_43 : (4:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_45 : (4:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_46 : (4:ZMod 8)≠6 := by decide
@[simp] theorem row8_ne_47 : (4:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_4 : -(4:ZMod 8)=4 := by decide
@[simp] theorem row8_half_4 : (4:ZMod 8)+4=0 := by decide
@[simp] theorem row8_val_4 : (4:ZMod 8).val=4 := by rfl
@[simp] theorem row8_ne_50 : (5:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_51 : (5:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_52 : (5:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_53 : (5:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_54 : (5:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_56 : (5:ZMod 8)≠6 := by decide
@[simp] theorem row8_ne_57 : (5:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_5 : -(5:ZMod 8)=3 := by decide
@[simp] theorem row8_half_5 : (5:ZMod 8)+4=1 := by decide
@[simp] theorem row8_val_5 : (5:ZMod 8).val=5 := by rfl
@[simp] theorem row8_ne_60 : (6:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_61 : (6:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_62 : (6:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_63 : (6:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_64 : (6:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_65 : (6:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_67 : (6:ZMod 8)≠7 := by decide
@[simp] theorem row8_neg_6 : -(6:ZMod 8)=2 := by decide
@[simp] theorem row8_half_6 : (6:ZMod 8)+4=2 := by decide
@[simp] theorem row8_val_6 : (6:ZMod 8).val=6 := by rfl
@[simp] theorem row8_ne_70 : (7:ZMod 8)≠0 := by decide
@[simp] theorem row8_ne_71 : (7:ZMod 8)≠1 := by decide
@[simp] theorem row8_ne_72 : (7:ZMod 8)≠2 := by decide
@[simp] theorem row8_ne_73 : (7:ZMod 8)≠3 := by decide
@[simp] theorem row8_ne_74 : (7:ZMod 8)≠4 := by decide
@[simp] theorem row8_ne_75 : (7:ZMod 8)≠5 := by decide
@[simp] theorem row8_ne_76 : (7:ZMod 8)≠6 := by decide
@[simp] theorem row8_neg_7 : -(7:ZMod 8)=1 := by decide
@[simp] theorem row8_half_7 : (7:ZMod 8)+4=3 := by decide
@[simp] theorem row8_val_7 : (7:ZMod 8).val=7 := by rfl

theorem row_cases (r : ZMod 8) :
    r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by
  have hv := ZMod.val_lt r
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 ∨ r.val=6 ∨ r.val=7 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr
  all_goals rw [← ZMod.natCast_zmod_val r,hr]
  all_goals decide

def crt (h k : ℕ) : ZMod (8*((2*h+1)^k*(2*h+1))) ≃+*
    ZMod 8 × ZMod ((2*h+1)^k*(2*h+1)) :=
  ZMod.chineseRemainder ((m_odd (h:=h) (k:=k)).coprime_two_left.pow_left 3)

def row (x : ZMod N) : ZMod 8 := (crt h k x).1
def col (x : ZMod N) : ZMod m := (crt h k x).2

def tag (r : ZMod 8) (c : ZMod m) : G×H :=
  if r=0 then (cosinePack c,0)
  else if r=1 then (0,oddPack c)
  else if r=2 then (sinePack c,0)
  else if r=3 then (0,-oddPack (-c))
  else if r=4 then (-cosinePack c,0)
  else if r=5 then (0,-oddPack c)
  else if r=6 then (-sinePack c,0)
  else (0,oddPack (-c))

def label (x : ZMod N) : G×H := tag (row x) (col x)

theorem tag_reflect (r : ZMod 8) (c : ZMod m) : tag (-r) (-c)=tag r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag,cosinePack_reflect,sinePack_reflect]

theorem tag_half (r : ZMod 8) (c : ZMod m) : tag (r+4) c=-tag r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag]

theorem row_natCast (j : ℕ) : row (j:ZMod N)=(j:ZMod 8) := by
  unfold row; rw [map_natCast]; rfl
theorem col_natCast (j : ℕ) : col (j:ZMod N)=(j:ZMod m) := by
  unfold col; rw [map_natCast]; rfl
theorem row_add (x y : ZMod N) : row (x+y)=row x+row y := by
  unfold row; rw [map_add]; rfl
theorem col_add (x y : ZMod N) : col (x+y)=col x+col y := by
  unfold col; rw [map_add]; rfl
theorem row_neg (x : ZMod N) : row (-x)=-row x := by
  unfold row; rw [map_neg]; rfl
theorem col_neg (x : ZMod N) : col (-x)=-col x := by
  unfold col; rw [map_neg]; rfl

theorem row_half : row ((4*m:ℕ):ZMod N)=4 := by
  rw [row_natCast]
  obtain ⟨r,hr⟩ := m_odd (h:=h) (k:=k)
  rw [hr,show 4*(2*r+1)=8*r+4 by ring]
  push_cast
  rw [show (8:ZMod 8)=0 by decide,zero_mul,zero_add]

theorem col_half : col ((4*m:ℕ):ZMod N)=0 := by
  rw [col_natCast,Nat.cast_mul,ZMod.natCast_self,mul_zero]

theorem label_reflect (x : ZMod N) : label (-x)=label x := by
  unfold label; rw [row_neg,col_neg,tag_reflect]
theorem label_half (x : ZMod N) : label (x+((4*m:ℕ):ZMod N))=-label x := by
  unfold label; rw [row_add,col_add,row_half,col_half,add_zero,tag_half]

theorem rows_parity (x : ZMod N) : x.val%2=(row x).val%2 := by
  have hr : row x=(x.val:ZMod 8) := by
    calc
      row x = row ((x.val:ℕ):ZMod N) := congrArg row (ZMod.natCast_zmod_val x).symm
      _ = _ := row_natCast _
  rw [hr,ZMod.val_natCast]
  have hh := Nat.mod_add_div x.val 8
  omega

theorem label_sector (x : ZMod N) :
    if x.val%2=0 then (label x).2=0 else (label x).1=0 := by
  rw [rows_parity]
  rcases row_cases (row x) with hr|hr|hr|hr|hr|hr|hr|hr <;> simp [label,tag,hr]

theorem tag_zero (r : ZMod 8) (c : ZMod m) :
    tag r c=0 ↔ (r=2 ∨ r=6) ∧ c=0 := by
  rw [Prod.ext_iff]
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tag,cosinePack_nonzero,sinePack_zero_iff,oddPack_nonzero]

theorem label_zero_iff (x : ZMod N) : label x=0 ↔ lam x=0 := by
  have hdiv : 2∣N := ⟨4*m,by ring⟩
  have hf := eigenvalue_fibre_sum 2 Nat.prime_two hdiv x
  rw [show N/2=4*m by omega] at hf
  have hf' : eigenvalue x+eigenvalue (x+((4*m:ℕ):ZMod N))=0 := by
    simpa [Fin.sum_univ_two] using hf
  have hl : lam x+lam (x+((4*m:ℕ):ZMod N))=0 := by
    simpa [lam,Complex.add_re] using congrArg Complex.re hf'
  have hEq : lam x=0 ↔ x+((4*m:ℕ):ZMod N)=-x := by
    constructor
    · intro hz
      have he : lam (x+((4*m:ℕ):ZMod N))=lam x := by linarith
      rcases (lam_eq_iff _ _).mp he with he|he
      · have hzero : ((4*m:ℕ):ZMod N)=0 := by linear_combination he
        have hv := congrArg ZMod.val hzero
        have hm : 0<m := by positivity
        have hlt : 4*m<8*m := by omega
        rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hv
        omega
      · exact he
    · intro he; rw [he,lam_neg] at hl; linarith
  have hcoord : x+((4*m:ℕ):ZMod N)=-x ↔ row x+4=-row x ∧ col x=-col x := by
    constructor
    · intro he
      refine ⟨?_,?_⟩
      · have hh := congrArg row he; rwa [row_add,row_half,row_neg] at hh
      · have hh := congrArg col he; rwa [col_add,col_half,add_zero,col_neg] at hh
    · rintro ⟨hr,hc⟩
      apply (crt h k).injective
      apply Prod.ext
      · change row (x+((4*m:ℕ):ZMod N))=row (-x)
        rwa [row_add,row_half,row_neg]
      · change col (x+((4*m:ℕ):ZMod N))=col (-x)
        rwa [col_add,col_half,add_zero,col_neg]
  have hr : row x+4=-row x ↔ row x=2 ∨ row x=6 := by
    rcases row_cases (row x) with hr|hr|hr|hr|hr|hr|hr|hr <;> simp [hr]
  have hc : col x=-col x ↔ col x=0 := by
    constructor
    · intro he
      have hu : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).2 (m_odd (h:=h) (k:=k)).coprime_two_left
      obtain ⟨u,hu⟩ := hu
      have hh : (2:ZMod m)*col x=0 := by linear_combination he
      rw [← hu] at hh
      have hg := congrArg (fun z : ZMod m => (↑u⁻¹:ZMod m)*z) hh
      simpa [← mul_assoc] using hg
    · intro h; simp [h]
  rw [hEq,hcoord,hr,hc]
  exact tag_zero _ _

theorem tag_collision (r s : ZMod 8) (c d : ZMod m)
    (hp : r.val%2=s.val%2) (he : tag r c=tag s d) :
    (r=s ∧ c=d) ∨ (r=-s ∧ c=-d) := by
  have hC (a b : ZMod m) : -cosinePack a≠cosinePack b := Ne.symm (cosinePack_ne_neg b a)
  have hO (a b : ZMod m) : -oddPack a≠oddPack b := Ne.symm (oddPack_ne_neg b a)
  have hCS (a b : ZMod m) : -cosinePack a≠sinePack b := by
    intro h; exact cosine_sine_ne_neg a b (by linear_combination -h)
  have hSC (a b : ZMod m) : sinePack a≠cosinePack b := Ne.symm (cosine_sine_ne b a)
  have hSC' (a b : ZMod m) : -sinePack a≠cosinePack b := Ne.symm (cosine_sine_ne_neg b a)
  have hSC'' (a b : ZMod m) : sinePack a≠ -cosinePack b := Ne.symm (hCS b a)
  have heG := congrArg Prod.fst he
  have heH := congrArg Prod.snd he
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases row_cases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hp
  all_goals simp [tag,cosinePack_eq,cosinePack_ne_neg,hC,
    sinePack_eq,sinePack_eq_neg,oddPack_eq,oddPack_ne_neg,hO,
    cosine_sine_ne,cosine_sine_ne_neg,hCS,hSC,hSC',hSC''] at heG heH ⊢
  all_goals first | exact heG | exact heH | exact heG.symm | exact heH.symm | linear_combination -heG | linear_combination -heH | tauto | exact (sinePack_eq_neg c d).mp (by simpa using congrArg Neg.neg heG)

theorem label_same_parity (x y : ZMod N) (hp : x.val%2=y.val%2)
    (he : label x=label y) : lam x=lam y := by
  rw [rows_parity,rows_parity] at hp
  have ht : tag (row x) (col x)=tag (row y) (col y) := he
  rcases tag_collision _ _ _ _ hp ht with hh|hh
  · exact (lam_eq_iff _ _).mpr (Or.inl ((crt h k).injective (Prod.ext hh.1 hh.2)))
  · apply (lam_eq_iff _ _).mpr
    right
    apply (crt h k).injective
    exact Prod.ext (hh.1.trans (row_neg y).symm) (hh.2.trans (col_neg y).symm)

#print axioms label_reflect
#print axioms label_half
#print axioms label_sector
#print axioms label_zero_iff
#print axioms tag_collision
#print axioms label_same_parity
end CyclePilotEightfoldLabels
