import CyclePilotEightfoldMasks

/-! Cosine/sine/noncentral packed tags, with exact signed separation. -/
noncomputable section
namespace CyclePilotEightfoldPacks
open scoped BigOperators
open Finset CyclePilotBalancedDigits CyclePilotCenteredRank CyclePilotFourfoldTopDigit
open CyclePilotFourfoldPowerTags CyclePilotEightfoldMasks

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)
local notation "G" => ((A×ZMod K)×ZMod 3)
local notation "H" => ((A×ZMod p)×ZMod 3)

def cosinePack (c : ZMod m) : G := (cosineTag c,liftedMask c)
def sinePack (c : ZMod m) : G := (sineLarge c,0)
def oddPack (c : ZMod m) : H := (sineTag c,liftedMask c)

theorem cosinePack_reflect (c : ZMod m) : cosinePack (-c)=cosinePack c := by
  simp [cosinePack,cosineTag_reflect,liftedMask_reflect]

theorem sinePack_reflect (c : ZMod m) : sinePack (-c)=-sinePack c := by
  simp [sinePack,sineLarge_reflect]

theorem cosinePack_nonzero (c : ZMod m) : cosinePack c≠0 := by
  simp [cosinePack,Prod.ext_iff,liftedMask_nonzero]

theorem sinePack_zero_iff (c : ZMod m) : sinePack c=0 ↔ c=0 := by
  constructor
  · intro he
    exact (sineLarge_zero_iff c).mp (congrArg Prod.fst he)
  · rintro rfl
    simp [sinePack,sineLarge_zero]

theorem oddPack_nonzero (c : ZMod m) : oddPack c≠0 := by
  simp [oddPack,Prod.ext_iff,liftedMask_nonzero]

theorem cosinePack_signed (c d : ZMod m) (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (he : a • cosinePack c=b • cosinePack d) : a=b ∧ (c=d ∨ c=-d) := by
  apply cosineTag_signed_inj c d a b ha hb
  exact congrArg Prod.fst he

theorem sinePack_inj : Function.Injective (sinePack (h:=h) (k:=k)) := by
  intro x y he
  exact sineLarge_inj (congrArg Prod.fst he)

theorem oddPack_signed (c d : ZMod m) (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (he : a • oddPack c=b • oddPack d) : a=b ∧ c=d := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨rfl,sineTag_injective (by simpa [oddPack] using hf)⟩
  · have hh : sineTag c= -sineTag d := by simpa [oddPack] using hf
    have hc := sineTag_injective (hh.trans (sineTag_reflect d).symm)
    have hs' : liftedMask c= -liftedMask d := by simpa [oddPack] using hs
    rw [hc,liftedMask_reflect] at hs'
    exact False.elim (liftedMask_not_neg d hs')
  · have hh : -sineTag c=sineTag d := by simpa [oddPack] using hf
    have hc := sineTag_injective ((sineTag_reflect c).trans hh)
    have hs' : -liftedMask c=liftedMask d := by simpa [oddPack] using hs
    rw [← hc,liftedMask_reflect] at hs'
    exact False.elim (liftedMask_not_neg c hs'.symm)
  · exact ⟨rfl,sineTag_injective (by simpa [oddPack] using hf)⟩

theorem cosinePack_eq (c d : ZMod m) :
    cosinePack c=cosinePack d ↔ c=d ∨ c=-d := by
  constructor
  · intro he
    exact (cosinePack_signed c d 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using he)).2
  · rintro (rfl|rfl)
    · rfl
    · exact cosinePack_reflect d

theorem cosinePack_ne_neg (c d : ZMod m) : cosinePack c≠ -cosinePack d := by
  intro he
  have hh := (cosinePack_signed c d 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simpa using he)).1
  omega

theorem sinePack_eq (c d : ZMod m) : sinePack c=sinePack d ↔ c=d :=
    ⟨fun he => sinePack_inj he,fun he => congrArg sinePack he⟩

theorem sinePack_eq_neg (c d : ZMod m) : sinePack c=-sinePack d ↔ c=-d := by
  rw [← sinePack_reflect,sinePack_eq]

theorem oddPack_eq (c d : ZMod m) : oddPack c=oddPack d ↔ c=d := by
  constructor
  · intro he
    exact (oddPack_signed c d 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using he)).2
  · rintro rfl; rfl

theorem oddPack_ne_neg (c d : ZMod m) : oddPack c≠ -oddPack d := by
  intro he
  have hh := (oddPack_signed c d 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simpa using he)).1
  omega

theorem cosine_sine_ne (c d : ZMod m) : cosinePack c≠sinePack d := by
  intro he
  exact liftedMask_nonzero c (congrArg Prod.snd he)

theorem cosine_sine_ne_neg (c d : ZMod m) : cosinePack c≠ -sinePack d := by
  rw [← sinePack_reflect]
  exact cosine_sine_ne _ _

theorem cosinePack_fibre (hp3 : 3≤p) (c : ZMod m) :
    ∑ l : Fin p,cosinePack (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [cosinePack,Prod.fst_sum,Prod.fst_zero]
    exact cosineTag_fibre_sum (by omega) c
  · simp only [cosinePack,Prod.snd_sum,Prod.snd_zero]
    exact liftedMask_fibre hp3 c

theorem sinePack_fibre (c : ZMod m) :
    ∑ l : Fin p,sinePack (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [sinePack,Prod.fst_sum,Prod.fst_zero]
    exact sineLarge_fibre c
  · simp [sinePack,Prod.snd_sum]

theorem oddPack_fibre (hp3 : 3≤p) (c : ZMod m) :
    ∑ l : Fin p,oddPack (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [oddPack,Prod.fst_sum,Prod.fst_zero]
    exact sineTag_fibre_sum c
  · simp only [oddPack,Prod.snd_sum,Prod.snd_zero]
    exact liftedMask_fibre hp3 c

theorem oddPack_reflected_fibre (hp3 : 3≤p) (c : ZMod m) :
    ∑ l : Fin p,oddPack (-(c+((q*l.val:ℕ):ZMod m)))=0 := by
  apply Prod.ext
  · simp only [oddPack,sineTag_reflect,Prod.fst_sum,Prod.fst_zero,sum_neg_distrib]
    rw [sineTag_fibre_sum,neg_zero]
  · simp only [oddPack,liftedMask_reflect,Prod.snd_sum,Prod.snd_zero]
    exact liftedMask_fibre hp3 c

#print axioms cosinePack_signed
#print axioms oddPack_signed
#print axioms cosine_sine_ne_neg
#print axioms cosinePack_fibre
#print axioms sinePack_fibre
#print axioms oddPack_fibre
#print axioms oddPack_reflected_fibre
end CyclePilotEightfoldPacks
