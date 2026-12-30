import CyclePilotDyadicPhysicalUAM
import CyclePilotDyadicMarkers
/-! Larger dyadic orders: one odd unit marker distinguishes arbitrary many
regular quarter rows, while the checked cosine and sine endpoints share
the zero marker. -/
noncomputable section
namespace CyclePilotDyadicLargePack
open scoped BigOperators
open Finset CyclePilotDyadicMarkers CyclePilotEightfoldSmall CyclePilotEightfoldPacks
open CyclePilotFourfoldPowerTags CyclePilotDyadicPhysical
variable {a h k : ℕ} {B : Type*} [AddCommGroup B] (T : Top h B)
local notation "t" => (2^a)
local notation "RR" => (t+1)
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "A" => (Fin k→ZMod p)
local notation "G" => ((A×B)×ZMod RR)
local notation "H₀" => ((A×ZMod p)×ZMod 3)
local notation "H" => (H₀×ZMod RR)

def evenTag (i : ℕ) (c : ZMod m) : G :=
  if i=0 then (cpack T c,0)
  else if i=2*t then (spack T c,0)
  else (regular T c,((i/2:ℕ):ZMod RR)*marker c)
def oddTag (i : ℕ) (c : ZMod m) : H :=
    (oddPack c,((i/2:ℕ):ZMod RR)*marker c)

def base (i : ℕ) (c : ZMod m) : G×H :=
  if i%2=0 then (evenTag (a:=a) T i c,0) else (0,oddTag i c)

theorem even_marker_nonzero (ho : Odd RR) (i : ℕ) (hi : i≤2*t) (heven : i%2=0)
    (h0 : i≠0) (h1 : i≠2*t) (c : ZMod m) :
    ((i/2:ℕ):ZMod RR)*marker c≠0 :=
  marker_product_nonzero ho _ (by omega) (by omega) c

theorem even_eq (ho : Odd RR) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hie : i%2=0) (hje : j%2=0) (c d : ZMod m)
    (he : evenTag (a:=a) T i c=evenTag (a:=a) T j d) : i=j ∧ (c=d ∨ (i=0 ∧ c=-d)) := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · subst i; subst j
    have hh := (cpack_eq T c d).mp (by simpa [evenTag] using hf)
    exact ⟨rfl,hh.elim Or.inl (fun hh => Or.inr ⟨rfl,hh⟩)⟩
  · subst i
    by_cases hj1 : j=2*t
    · exfalso
      exact cpack_spack_ne T _ _ (by simpa [evenTag,hj0,hj1] using hf)
    · exfalso
      exact even_marker_nonzero ho j hj hje hj0 hj1 d (by simpa [evenTag,hj0,hj1] using hs.symm)
  · subst j
    by_cases hi1 : i=2*t
    · exfalso
      exact cpack_spack_ne T _ _ (by simpa [evenTag,hi0,hi1] using hf.symm)
    · exfalso
      exact even_marker_nonzero ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hi1] using hs)
  · by_cases hi1 : i=2*t <;> by_cases hj1 : j=2*t
    · exact ⟨hi1.trans hj1.symm,Or.inl (spack_inj T (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf))⟩
    · exfalso
      exact even_marker_nonzero ho j hj hje hj0 hj1 d (by simpa [evenTag,hi0,hj0,hi1,hj1] using hs.symm)
    · exfalso
      exact even_marker_nonzero ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hj0,hi1,hj1] using hs)
    · have hc := regular_inj T (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf)
      subst d
      have he' : ((i/2:ℕ):ZMod RR)*marker c=((j/2:ℕ):ZMod RR)*marker c := by
        simpa [evenTag,hi0,hj0,hi1,hj1] using hs
      have hh := marker_product_injective ho (i/2) (j/2) (by omega) (by omega) c he'
      exact ⟨by omega,Or.inl rfl⟩

theorem even_neg_eq (ho : Odd RR) (hn : ∀ a b,T.U a≠ -T.U b)
    (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hie : i%2=0) (hje : j%2=0) (c d : ZMod m)
    (he : evenTag (a:=a) T i c= -evenTag (a:=a) T j d) : i=j ∧ i=2*t ∧ c=-d := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · subst i; subst j
    exact False.elim (cpack_ne_neg T _ _ (by simpa [evenTag] using hf))
  · subst i
    by_cases hj1 : j=2*t
    · exfalso
      have hh : cpack T c= -spack T d := by simpa [evenTag,hj0,hj1] using hf
      exact cpack_spack_ne T c (-d) (by rwa [spack_reflect])
    · exact False.elim (even_marker_nonzero ho j hj hje hj0 hj1 d (by simpa [evenTag,hj0,hj1] using congrArg Neg.neg hs.symm))
  · subst j
    by_cases hi1 : i=2*t
    · exfalso
      have hh : cpack T d= -spack T c := by simpa [evenTag,hi0,hi1] using (congrArg Neg.neg hf).symm
      exact cpack_spack_ne T d (-c) (by rwa [spack_reflect])
    · exact False.elim (even_marker_nonzero ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hi1] using hs))
  · by_cases hi1 : i=2*t <;> by_cases hj1 : j=2*t
    · refine ⟨hi1.trans hj1.symm,hi1,?_⟩
      apply spack_inj T
      rw [spack_reflect]
      simpa [evenTag,hi0,hj0,hi1,hj1] using hf
    · exact False.elim (even_marker_nonzero ho j hj hje hj0 hj1 d (by simpa [evenTag,hi0,hj0,hi1,hj1] using congrArg Neg.neg hs.symm))
    · exact False.elim (even_marker_nonzero ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hj0,hi1,hj1] using hs))
    · exact False.elim (regular_ne_neg T hn c d (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf))

theorem odd_eq (ho : Odd RR) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hio : i%2≠0) (hjo : j%2≠0) (c d : ZMod m)
    (he : oddTag (a:=a) i c=oddTag j d) : i=j ∧ c=d := by
  have hc := (oddPack_eq c d).mp (congrArg Prod.fst he)
  subst d
  have hh := marker_product_injective ho (i/2) (j/2) (by omega) (by omega) c (congrArg Prod.snd he)
  exact ⟨by omega,rfl⟩

theorem odd_ne_neg (i j : ℕ) (c d : ZMod m) : oddTag (a:=a) i c≠ -oddTag j d := by
  intro he
  exact oddPack_ne_neg c d (congrArg Prod.fst he)

theorem base_eq (ho : Odd RR) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t) (hp : i%2=j%2)
    (c d : ZMod m) (he : base (a:=a) T i c=base (a:=a) T j d) : i=j ∧ (c=d ∨ (i=0 ∧ c=-d)) := by
  by_cases hie : i%2=0
  · have hje := hp.symm.trans hie
    exact even_eq T ho i j hi hj hie hje c d (by simpa [base,hie,hje] using congrArg Prod.fst he)
  · have hje : j%2≠0 := fun hh => hie (hp.trans hh)
    obtain ⟨hh,hc⟩ := odd_eq (a:=a) ho i j hi hj hie hje c d (by simpa [base,hie,hje] using congrArg Prod.snd he)
    exact ⟨hh,Or.inl hc⟩

theorem base_neg_eq (ho : Odd RR) (hn : ∀ a b,T.U a≠ -T.U b)
    (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t) (hp : i%2=j%2)
    (c d : ZMod m) (he : base (a:=a) T i c= -base (a:=a) T j d) : i=j ∧ i=2*t ∧ c=-d := by
  by_cases hie : i%2=0
  · have hje := hp.symm.trans hie
    exact even_neg_eq T ho hn i j hi hj hie hje c d (by simpa [base,hie,hje] using congrArg Prod.fst he)
  · have hje : j%2≠0 := fun hh => hie (hp.trans hh)
    exact False.elim (odd_ne_neg (a:=a) i j c d (by simpa [base,hie,hje] using congrArg Prod.snd he))

theorem base_zero (ho : Odd RR) (ht : 0<t) (i : ℕ) (hi : i≤2*t) (c : ZMod m) :
    base (a:=a) T i c=0 ↔ i=2*t ∧ c=0 := by
  constructor
  · intro he
    by_cases hie : i%2=0
    · have hh := congrArg Prod.fst he
      have hf := congrArg Prod.fst hh
      have hs := congrArg Prod.snd hh
      by_cases hi0 : i=0
      · exact False.elim (cpack_nonzero T c (by simpa [base,evenTag,hie,hi0] using hf))
      · by_cases hi1 : i=2*t
        · exact ⟨hi1,(spack_zero_iff T c).mp (by simpa [base,evenTag,hie,hi0,hi1] using hf)⟩
        · exact False.elim (even_marker_nonzero ho i hi hie hi0 hi1 c (by simpa [base,evenTag,hie,hi0,hi1] using hs))
    · exact False.elim (oddPack_nonzero c (by simpa [base,oddTag,hie] using congrArg Prod.fst (congrArg Prod.snd he)))
  · rintro ⟨rfl,rfl⟩
    have ht0 : 2*t≠0 := by omega
    have he : (2*t)%2=0 := by omega
    have hzero := (spack_zero_iff (k:=k) T 0).mpr rfl
    simp [base,evenTag,ht0,he,hzero]

theorem base_fibre (hp : 3≤p) (i : ℕ) (c : ZMod m) :
    ∑ l : Fin p,base (a:=a) T i (c+((q*l.val:ℕ):ZMod m))=0 := by
  by_cases hie : i%2=0
  · apply Prod.ext
    · apply Prod.ext
      · by_cases hi0 : i=0
        · simpa [base,evenTag,hie,hi0,Prod.fst_sum] using cpack_fibre T c
        · by_cases hi1 : i=2*t
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum] using spack_fibre T c
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum] using regular_fibre T c
      · by_cases hi0 : i=0
        · simp [base,evenTag,hie,hi0,Prod.fst_sum,Prod.snd_sum]
        · by_cases hi1 : i=2*t
          · simp [base,evenTag,hie,hi0,hi1,Prod.fst_sum,Prod.snd_sum]
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum,Prod.snd_sum] using marker_product_fibre (R:=RR) hp (i/2) c
    · simp [base,hie,Prod.snd_sum]
  · apply Prod.ext
    · simp [base,hie,Prod.fst_sum]
    · apply Prod.ext
      · simpa [base,oddTag,hie,Prod.fst_sum,Prod.snd_sum] using oddPack_fibre hp c
      · simpa [base,oddTag,hie,Prod.snd_sum] using marker_product_fibre (R:=RR) hp (i/2) c

theorem base_reflected_fibre (hp : 3≤p) (i : ℕ) (c : ZMod m) :
    ∑ l : Fin p,base (a:=a) T i (-(c+((q*l.val:ℕ):ZMod m)))=0 := by
  by_cases hie : i%2=0
  · apply Prod.ext
    · apply Prod.ext
      · by_cases hi0 : i=0
        · simpa only [base,evenTag,if_pos hie,if_pos hi0,Prod.fst_sum,Prod.fst_zero,cpack_reflect T] using cpack_fibre T c
        · by_cases hi1 : i=2*t
          · simp only [base,evenTag,if_pos hie,if_neg hi0,if_pos hi1,Prod.fst_sum,Prod.fst_zero,spack_reflect T,sum_neg_distrib,spack_fibre T,neg_zero]
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum] using regular_reflected_fibre T c
      · by_cases hi0 : i=0
        · simp [base,evenTag,hie,hi0,Prod.fst_sum,Prod.snd_sum]
        · by_cases hi1 : i=2*t
          · simp [base,evenTag,hie,hi0,hi1,Prod.fst_sum,Prod.snd_sum]
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum,Prod.snd_sum] using marker_product_reflected_fibre (R:=RR) hp (i/2) c
    · simp [base,hie,Prod.snd_sum]
  · apply Prod.ext
    · simp [base,hie,Prod.fst_sum]
    · apply Prod.ext
      · simpa [base,oddTag,hie,Prod.fst_sum,Prod.snd_sum] using oddPack_reflected_fibre hp c
      · simpa [base,oddTag,hie,Prod.snd_sum] using marker_product_reflected_fibre (R:=RR) hp (i/2) c

def pack (ho : Odd RR) (ht : 0<t) (hp : 3≤p) (hn : ∀ a b,T.U a≠ -T.U b) : Pack a h k G H := {
  f := base (a:=a) T
  cosine := by intro c; simp [base,evenTag,cpack_reflect T]
  sine := by
    intro c
    have ht0 : 2*t≠0 := by omega
    have he : (2*t)%2=0 := by omega
    simp [base,evenTag,ht0,he,spack_reflect T]
  zero_iff := base_zero T ho ht
  eq := base_eq T ho
  neg_eq := base_neg_eq T ho hn
  sector := by intro i hi c; by_cases he : i%2=0 <;> simp [base,he]
  fibre := fun i _ c => base_fibre T hp i c
  fibre_reflected := fun i _ c => base_reflected_fibre T hp i c
}
#print axioms even_eq
#print axioms base_neg_eq
#print axioms base_fibre
#print axioms pack
end CyclePilotDyadicLargePack
