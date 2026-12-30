import CyclePilotEightfoldGeneric
/-! Lift a signed small top packing by the already verified balanced lower digits. -/
noncomputable section
namespace CyclePilotEightfoldSmall
open scoped BigOperators
open Finset CyclePilotBalancedDigits CyclePilotCenteredRank CyclePilotFourfoldPowerTags
open CyclePilotEightfoldPacks CyclePilotEightfoldGeneric
variable {h k : ℕ} {B : Type*} [AddCommGroup B]
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "A" => (Fin k → ZMod p)
local notation "H" => ((A×ZMod p)×ZMod 3)

structure Top (h : ℕ) (B : Type*) [AddCommGroup B] where
  C : ZMod (2*h+1) → B
  U : ZMod (2*h+1) → B
  S : ZMod (2*h+1) → B
  C_reflect : ∀ a,C (-a)=C a
  C_eq : ∀ a b,C a=C b ↔ a=b ∨ a=-b
  C_ne_neg : ∀ a b,C a≠ -C b
  U_inj : Function.Injective U
  S_inj : Function.Injective S
  S_neg : ∀ a,S (-a)=-S a
  S_zero : S 0=0
  C_ne_S : ∀ a b,C a≠S b
  U_ne_S : ∀ a b,U a≠S b
  C_sum : ∑ a,C a=0
  U_sum : ∑ a,U a=0
  S_sum : ∑ a,S a=0

variable (T : Top h B)

def cpack (c : ZMod m) : A×B :=
  if lower c=(q-1)/2 then (0,T.C (upperTag c))
  else if (q-1)/2<lower c then (lowerVec c,T.U (upperTag c))
  else (-lowerVec c,T.U (-upperTag c))

def spack (c : ZMod m) : A×B := (lowerVec c,T.S (upperTag c))

theorem cpack_reflect (c : ZMod m) : cpack T (-c)=cpack T c := by
  have hc := lower_bound c
  have hh := center_complement (h:=h) (k:=k)
  unfold cpack
  rw [lower_reflect,lowerVec_reflect,upperTag_reflect,T.C_reflect]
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

theorem spack_reflect (c : ZMod m) : spack T (-c)=-spack T c := by
  unfold spack
  rw [lowerVec_reflect,upperTag_reflect,T.S_neg]
  rfl

theorem spack_inj : Function.Injective (spack (k:=k) T) := by
  intro c d he
  exact lower_upper_injective
    (lowerVec_injective c d (congrArg Prod.fst he))
    (upperTag_injective c d (T.S_inj (congrArg Prod.snd he)))

theorem spack_zero_iff (c : ZMod m) : spack T c=0 ↔ c=0 := by
  have hh := sineTag_zero (h:=h) (k:=k)
  have hs : spack T (0:ZMod m)=0 := by
    have h₁ : lowerVec (0:ZMod m)=0 := congrArg Prod.fst hh
    have h₂ : upperTag (0:ZMod m)=0 := congrArg Prod.snd hh
    simp [spack,h₁,h₂,T.S_zero]
  exact ⟨fun he => spack_inj T (he.trans hs.symm),fun he => he ▸ hs⟩

theorem cpack_nonzero (c : ZMod m) : cpack T c≠0 := by
  unfold cpack
  by_cases hc : lower c=(q-1)/2
  · have hne := T.C_ne_S (upperTag c) 0
    simp only [T.S_zero] at hne
    simp [hc,Prod.ext_iff,hne]
  · have hnz : lowerVec c≠0 := fun he => hc ((lowerVec_zero_iff c).mp he)
    by_cases hl : (q-1)/2<lower c <;> simp [hc,hl,Prod.ext_iff,hnz]

theorem oriented_cpack (c : ZMod m) : cpack T (oriented c)=cpack T c := by
  unfold oriented
  split_ifs <;> simp [cpack_reflect]

theorem oriented_signed (x y : ZMod m)
    (hx : (q-1)/2≤lower x) (hy : (q-1)/2≤lower y)
    (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (he : a • cpack T x=b • cpack T y) :
    a=b ∧ (x=y ∨ x=-y) := by
  have hh := center_complement (h:=h) (k:=k)
  by_cases hx0 : lower x=(q-1)/2 <;> by_cases hy0 : lower y=(q-1)/2
  · have ht : a • T.C (upperTag x)=b • T.C (upperTag y) := by
      simpa [cpack,hx0,hy0] using congrArg Prod.snd he
    have hab : a=b := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · rfl
      · exact False.elim (T.C_ne_neg _ _ (by simpa using ht))
      · exact False.elim (T.C_ne_neg _ _ (by simpa using ht.symm))
      · rfl
    subst b
    have he' : T.C (upperTag x)=T.C (upperTag y) := by
      rcases ha with rfl|rfl <;> simpa using ht
    refine ⟨rfl,?_⟩
    rcases (T.C_eq _ _).mp he' with h1|h2
    · left
      exact lower_upper_injective (hx0.trans hy0.symm) (upperTag_injective x y h1)
    · right
      apply lower_upper_injective
      · rw [lower_reflect,hy0,hx0,hh]
      · apply upperTag_injective
        rwa [upperTag_reflect]
  · have hlt : (q-1)/2<lower y := by omega
    have he' := congrArg Prod.fst he
    have hh' : b • lowerVec y=0 := by simpa [cpack,hx0,hy0,hlt] using he'.symm
    have hz : lowerVec y=0 := by rcases hb with rfl|rfl <;> simpa using hh'
    exact False.elim (hy0 ((lowerVec_zero_iff y).mp hz))
  · have hlt : (q-1)/2<lower x := by omega
    have he' := congrArg Prod.fst he
    have hh' : a • lowerVec x=0 := by simpa [cpack,hx0,hy0,hlt] using he'
    have hz : lowerVec x=0 := by rcases ha with rfl|rfl <;> simpa using hh'
    exact False.elim (hx0 ((lowerVec_zero_iff x).mp hz))
  · have hltx : (q-1)/2<lower x := by omega
    have hlty : (q-1)/2<lower y := by omega
    have he' : a • lowerVec x=b • lowerVec y := by
      simpa [cpack,hx0,hy0,hltx,hlty] using congrArg Prod.fst he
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
    have ht : a • T.U (upperTag x)=a • T.U (upperTag y) := by
      simpa [cpack,hx0,hy0,hltx,hlty] using congrArg Prod.snd he
    have hu : upper x=upper y := by
      apply upperTag_injective
      apply T.U_inj
      rcases ha with rfl|rfl <;> simpa using ht
    exact ⟨rfl,Or.inl (lower_upper_injective hl hu)⟩

theorem cpack_signed (x y : ZMod m) (a b : ℤ)
    (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1) (he : a • cpack T x=b • cpack T y) :
    a=b ∧ (x=y ∨ x=-y) := by
  have he' : a • cpack T (oriented x)=b • cpack T (oriented y) := by
    simpa only [oriented_cpack] using he
  obtain ⟨hab,hh⟩ := oriented_signed T (oriented x) (oriented y)
    (oriented_lower x) (oriented_lower y) a b ha hb he'
  refine ⟨hab,?_⟩
  rcases oriented_choice x with hx|hx <;> rcases oriented_choice y with hy|hy <;> rw [hx,hy] at hh <;>
    rcases hh with hh|hh
  all_goals try simp only [neg_neg] at hh
  all_goals first | exact Or.inl hh | exact Or.inr hh | exact Or.inl (by linear_combination -hh) | exact Or.inr (by linear_combination -hh)

theorem cpack_eq (c d : ZMod m) : cpack T c=cpack T d ↔ c=d ∨ c=-d := by
  constructor
  · intro he
    exact (cpack_signed T c d 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using he)).2
  · rintro (rfl|rfl)
    · rfl
    · exact cpack_reflect T d

theorem cpack_ne_neg (c d : ZMod m) : cpack T c≠ -cpack T d := by
  intro he
  have hh := (cpack_signed T c d 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simpa using he)).1
  omega

theorem cpack_spack_ne (c d : ZMod m) : cpack T c≠spack T d := by
  intro he
  have hh := congrArg Prod.snd he
  unfold cpack spack at hh
  split_ifs at hh
  · exact T.C_ne_S _ _ hh
  · exact T.U_ne_S _ _ hh
  · exact T.U_ne_S _ _ hh

theorem upper_sum {D : Type*} [AddCommMonoid D] (f : ZMod p→D) (c : ZMod m) :
    ∑ l : Fin p,f (upperTag (c+((q*l.val:ℕ):ZMod m)))=∑ a,f a := by
  unfold upperTag upperInt
  rw [sum_upper_fibre c (fun r => f (((r:ℤ)-h:ℤ):ZMod p))]
  apply Fintype.sum_equiv (Equiv.addRight (-(h:ZMod p)))
  intro u
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val,sub_eq_add_neg]
  rfl

theorem cpack_fibre (c : ZMod m) :
    ∑ l : Fin p,cpack T (c+((q*l.val:ℕ):ZMod m))=0 := by
  classical
  have hl (l : Fin p) : lower (c+((q*l.val:ℕ):ZMod m))=lower c :=
    lower_fibre p_pos q_pos c l.val
  unfold cpack
  simp_rw [hl]
  split_ifs with hc hp
  · apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum,Prod.snd_zero]
      rw [upper_sum,T.C_sum]
  · apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero,lowerVec_fibre,sum_const,Finset.card_univ,Fintype.card_fin]
      exact digit_exponent h k _
    · simp only [Prod.snd_sum,Prod.snd_zero]
      rw [upper_sum,T.U_sum]
  · apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero,lowerVec_fibre,sum_neg_distrib,sum_const,Finset.card_univ,Fintype.card_fin,digit_exponent,neg_zero]
    · simp only [Prod.snd_sum,Prod.snd_zero]
      rw [upper_sum (fun a => T.U (-a))]
      rw [← T.U_sum]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (by intro a; rfl)

theorem spack_fibre (c : ZMod m) :
    ∑ l : Fin p,spack T (c+((q*l.val:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simp only [spack,Prod.fst_sum,Prod.fst_zero,lowerVec_fibre,sum_const,Finset.card_univ,Fintype.card_fin]
    exact digit_exponent h k _
  · simp only [spack,Prod.snd_sum,Prod.snd_zero]
    rw [upper_sum,T.S_sum]

def pack (hp : 3≤p) : Pack h k (A×B) H := {
  cosinePack := cpack T
  sinePack := spack T
  oddPack := oddPack
  cosinePack_reflect := cpack_reflect T
  sinePack_reflect := spack_reflect T
  cosinePack_nonzero := cpack_nonzero T
  sinePack_zero_iff := spack_zero_iff T
  oddPack_nonzero := oddPack_nonzero
  cosinePack_eq := cpack_eq T
  cosinePack_ne_neg := cpack_ne_neg T
  sinePack_eq := fun c d => ⟨fun he => spack_inj T he,congrArg _⟩
  sinePack_eq_neg := fun c d => by rw [← spack_reflect T]; exact ⟨fun he => spack_inj T he,congrArg _⟩
  oddPack_eq := oddPack_eq
  oddPack_ne_neg := oddPack_ne_neg
  cosine_sine_ne := cpack_spack_ne T
  cosine_sine_ne_neg := fun c d => by rw [← spack_reflect T]; exact cpack_spack_ne T _ _
  cosinePack_fibre := cpack_fibre T
  sinePack_fibre := spack_fibre T
  oddPack_fibre := oddPack_fibre hp
  oddPack_reflected_fibre := oddPack_reflected_fibre hp
}
#print axioms cpack_signed
#print axioms cpack_fibre
#print axioms spack_fibre
#print axioms pack
end CyclePilotEightfoldSmall
