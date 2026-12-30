import CyclePilotCenteredRank
import CyclePilotFourfoldTopDigit

/-! Signed prime-power cosine and sine labels on centered residue blocks. -/
noncomputable section
namespace CyclePilotFourfoldPowerTags
open scoped BigOperators
open Finset CyclePilotBalancedDigits CyclePilotCenteredRank CyclePilotFourfoldTopDigit
open CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)

def lowerVec (c : ZMod m) : A := digits h k (lower c)
def upperInt (c : ZMod m) : ℤ := (upper c:ℤ)-h
def upperTag (c : ZMod m) : ZMod p := (upperInt c:ℤ)
def sineTag (c : ZMod m) : A × ZMod p := (lowerVec c,upperTag c)

def cosineTag (c : ZMod m) : A × ZMod K :=
    if lower c=(q-1)/2 then (0,topLabel (upperTag c))
    else if (q-1)/2<lower c then (lowerVec c,(upperInt c:ℤ))
    else (-lowerVec c, -((upperInt c:ℤ):ZMod K))

theorem q_pos : 0<q := pow_pos (by omega) _
theorem p_pos : 0<p := by omega
theorem q_odd : Odd q := (show Odd p from ⟨h,by ring⟩).pow
theorem m_odd : Odd m := q_odd.mul (show Odd p from ⟨h,by ring⟩)

theorem lower_bound (c : ZMod m) : lower c<q := lower_lt q_pos c
theorem upper_bound (c : ZMod m) : upper c<p := upper_lt q_pos c

theorem lowerVec_injective (x y : ZMod m) (he : lowerVec x=lowerVec y) :
    lower x=lower y := digits_injective h k (lower_bound x) (lower_bound y) he

theorem lower_reflect (c : ZMod m) : lower (-c)=q-1-lower c :=
    lower_neg p_pos q_pos m_odd c

theorem upper_reflect (c : ZMod m) : upper (-c)=p-1-upper c :=
    upper_neg p_pos q_pos m_odd c

theorem lowerVec_reflect (c : ZMod m) : lowerVec (-c)=-lowerVec c := by
  unfold lowerVec
  rw [lower_reflect]
  exact digit_complement h k _ (lower_bound c)

theorem upperInt_reflect (c : ZMod m) : upperInt (-c)=-upperInt c := by
  unfold upperInt
  rw [upper_reflect]
  have hc := upper_bound c
  omega

theorem upperTag_reflect (c : ZMod m) : upperTag (-c)=-upperTag c := by
  simp [upperTag,upperInt_reflect]

theorem lowerVec_zero_iff (c : ZMod m) : lowerVec c=0 ↔ lower c=(q-1)/2 := by
  have hq := q_pos (h:=h) (k:=k)
  constructor
  · intro he
    apply digits_injective h k (lower_bound c) (by omega)
    exact he.trans (digits_center_zero h k).symm
  · intro he
    unfold lowerVec
    rw [he,digits_center_zero]

theorem upperTag_injective (x y : ZMod m) (he : upperTag x=upperTag y) :
    upper x=upper y := by
  unfold upperTag upperInt at he
  push_cast at he
  rw [sub_left_inj] at he
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (upper_bound x),ZMod.val_natCast_of_lt (upper_bound y)] at hv

theorem sineTag_injective : Function.Injective (sineTag (h:=h) (k:=k)) := by
  intro x y he
  exact lower_upper_injective
    (lowerVec_injective x y (congrArg Prod.fst he))
    (upperTag_injective x y (congrArg Prod.snd he))

theorem sineTag_reflect (c : ZMod m) : sineTag (-c)=-sineTag c := by
  unfold sineTag
  rw [lowerVec_reflect,upperTag_reflect]
  rfl

theorem center_complement : q-1-(q-1)/2=(q-1)/2 := by
  have hq := q_pos (h:=h) (k:=k)
  obtain ⟨r,hr⟩ := q_odd (h:=h) (k:=k)
  omega

theorem cosineTag_reflect (c : ZMod m) : cosineTag (-c)=cosineTag c := by
  have hc := lower_bound c
  have hh := center_complement (h:=h) (k:=k)
  unfold cosineTag
  rw [lower_reflect,lowerVec_reflect,upperTag_reflect,upperInt_reflect,topLabel_reflect,Int.cast_neg]
  by_cases h0 : lower c=(q-1)/2
  · rw [h0,hh]
    simp
  · have h0' : q-1-lower c≠(q-1)/2 := by omega
    rw [if_neg h0,if_neg h0']
    by_cases hp : (q-1)/2<lower c
    · have hn : ¬(q-1)/2<q-1-lower c := by omega
      simp [hp,hn]
    · have hn : (q-1)/2<q-1-lower c := by omega
      simp [hp,hn]

theorem cosineTag_nonzero (c : ZMod m) : cosineTag c≠0 := by
  unfold cosineTag
  by_cases he : lower c=(q-1)/2
  · simp only [he,if_true,ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,true_and]
    simpa [topLabel] using top_signed_nonzero h (representative (upperTag c))
      (representative_le h _) 1 (Or.inl rfl)
  · have hh : lowerVec c≠0 := fun hz => he ((lowerVec_zero_iff c).mp hz)
    by_cases hl : (q-1)/2<lower c <;> simp [he,hl,Prod.ext_iff,hh]

/-- Canonical orientation of the lower residue; reflection of the special
central residue remains arbitrary. -/
def oriented (c : ZMod m) : ZMod m :=
  if lower c<(q-1)/2 then -c else c

theorem oriented_lower (c : ZMod m) : (q-1)/2≤lower (oriented c) := by
  have hh := center_complement (h:=h) (k:=k)
  have hc := lower_bound c
  unfold oriented
  split_ifs with he
  · rw [lower_reflect]; omega
  · omega

theorem oriented_cosine (c : ZMod m) : cosineTag (oriented c)=cosineTag c := by
  unfold oriented
  split_ifs <;> simp [cosineTag_reflect]

theorem oriented_choice (c : ZMod m) : oriented c=c ∨ oriented c=-c := by
  unfold oriented
  split_ifs <;> simp

theorem modulus_large (h : ℕ) : 2*h+2≤modulus h := by
  unfold modulus topSize
  split_ifs <;> omega

theorem upperInt_cast_injective (x y : ZMod m)
    (he : ((upperInt x:ℤ):ZMod K)=((upperInt y:ℤ):ZMod K)) : upper x=upper y := by
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp he
  have hd : (K:ℤ)∣upperInt x-upperInt y := Int.modEq_iff_dvd.mp hmod.symm
  have hx := upper_bound x
  have hy := upper_bound y
  have hK := modulus_large h
  have hlt : |upperInt x-upperInt y|<(K:ℤ) := by
    rw [abs_lt]
    unfold upperInt
    omega
  have hh := Int.eq_zero_of_abs_lt_dvd hd hlt
  unfold upperInt at hh
  omega

/-- Signed separation on the positively oriented noncentral block and
the special central block. -/
theorem oriented_signed_inj (x y : ZMod m)
    (hx : (q-1)/2≤lower x) (hy : (q-1)/2≤lower y)
    (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (he : a • cosineTag x=b • cosineTag y) :
    a=b ∧ (x=y ∨ x=-y) := by
  have hh := center_complement (h:=h) (k:=k)
  by_cases hx0 : lower x=(q-1)/2 <;> by_cases hy0 : lower y=(q-1)/2
  · have he' := congrArg Prod.snd he
    have he'' : ((a*topOrdinal h (representative (upperTag x)):ℤ):ZMod K)=
        ((b*topOrdinal h (representative (upperTag y)):ℤ):ZMod K) := by
      simpa [cosineTag,hx0,hy0,topLabel,zsmul_eq_mul,Int.cast_mul] using he'
    obtain ⟨hr,hab⟩ := top_signed_eq h (representative_le h _) (representative_le h _) a b ha hb he''
    refine ⟨hab,?_⟩
    rcases representative_eq_reflect_pair (upperTag x) (upperTag y) hr with h1|h2
    · left
      exact lower_upper_injective (hx0.trans hy0.symm) (upperTag_injective x y h1)
    · right
      apply lower_upper_injective
      · rw [lower_reflect,hy0,hx0,hh]
      · apply upperTag_injective
        rwa [upperTag_reflect]
  · have hlt : (q-1)/2<lower y := by omega
    have he' := congrArg Prod.fst he
    have hh' : b • lowerVec y=0 := by simpa [cosineTag,hx0,hy0,hlt] using he'.symm
    have hz : lowerVec y=0 := by rcases hb with rfl|rfl <;> simpa using hh'
    exact False.elim (hy0 ((lowerVec_zero_iff y).mp hz))
  · have hlt : (q-1)/2<lower x := by omega
    have he' := congrArg Prod.fst he
    have hh' : a • lowerVec x=0 := by simpa [cosineTag,hx0,hy0,hlt] using he'
    have hz : lowerVec x=0 := by rcases ha with rfl|rfl <;> simpa using hh'
    exact False.elim (hx0 ((lowerVec_zero_iff x).mp hz))
  · have hltx : (q-1)/2<lower x := by omega
    have hlty : (q-1)/2<lower y := by omega
    have he' : a • lowerVec x=b • lowerVec y := by
      simpa [cosineTag,hx0,hy0,hltx,hlty] using congrArg Prod.fst he
    have hab : a=b := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · rfl
      · have hneg : lowerVec x=-lowerVec y := by simpa using he'
        have hL := lowerVec_injective x (-y) (by rwa [lowerVec_reflect])
        rw [lower_reflect] at hL
        omega
      · have hneg : -lowerVec x=lowerVec y := by simpa using he'
        have hL := lowerVec_injective (-x) y (by rwa [lowerVec_reflect])
        rw [lower_reflect] at hL
        omega
      · rfl
    subst b
    have hl : lower x=lower y := by
      apply lowerVec_injective
      rcases ha with rfl|rfl <;> simpa using he'
    have ht : a • ((upperInt x:ℤ):ZMod K)=a • ((upperInt y:ℤ):ZMod K) := by
      simpa [cosineTag,hx0,hy0,hltx,hlty] using congrArg Prod.snd he
    have hu : upper x=upper y := by
      apply upperInt_cast_injective
      rcases ha with rfl|rfl <;> simpa using ht
    exact ⟨rfl,Or.inl (lower_upper_injective hl hu)⟩

theorem cosineTag_signed_inj (x y : ZMod m) (a b : ℤ)
    (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1) (he : a • cosineTag x=b • cosineTag y) :
    a=b ∧ (x=y ∨ x=-y) := by
  have he' : a • cosineTag (oriented x)=b • cosineTag (oriented y) := by
    simpa only [oriented_cosine] using he
  obtain ⟨hab,hh⟩ := oriented_signed_inj (oriented x) (oriented y)
    (oriented_lower x) (oriented_lower y) a b ha hb he'
  refine ⟨hab,?_⟩
  rcases oriented_choice x with hx|hx <;> rcases oriented_choice y with hy|hy <;> rw [hx,hy] at hh <;>
    rcases hh with hh|hh
  all_goals try simp only [neg_neg] at hh
  all_goals first | exact Or.inl hh | exact Or.inr hh | exact Or.inl (by linear_combination -hh) | exact Or.inr (by linear_combination -hh)

#print axioms sineTag_injective
#print axioms sineTag_reflect
#print axioms cosineTag_reflect
#print axioms cosineTag_nonzero
#print axioms oriented_signed_inj
#print axioms cosineTag_signed_inj
end CyclePilotFourfoldPowerTags
