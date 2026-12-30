import CyclePilotDyadicMixedRegular
/-! Larger dyadic orders: one odd unit W.f distinguishes arbitrary many
regular quarter rows, while the checked cosine and sine endpoints share
the zero marker. -/
noncomputable section
namespace CyclePilotDyadicMixedLargePack
open scoped BigOperators
open Finset CyclePilotDyadicMixedMask CyclePilotDyadicMixedRegular CyclePilotCompactEightfold
open CyclePilotDyadicMixedPhysical
variable {a m : ℕ} [NeZero m] {E O : Type*} [AddCommGroup E] [AddCommGroup O]
variable (B : RowData m E O) (V : RegularData m E)
local notation "t" => (2^a)
local notation "RR" => (t+1)
local notation "G" => (E×ZMod RR)
local notation "H" => (O×ZMod RR)
variable (W : Mask m (2^a+1))

def evenTag (i : ℕ) (c : ZMod m) : G :=
  if i=0 then (B.C c,0)
  else if i=2*t then (B.S c,0)
  else (V.f c,((i/2:ℕ):ZMod RR)*W.f c)
def oddTag (i : ℕ) (c : ZMod m) : H :=
    (B.U c,((i/2:ℕ):ZMod RR)*W.f c)

def base (i : ℕ) (c : ZMod m) : G×H :=
  if i%2=0 then (evenTag B V W i c,0) else (0,oddTag B W i c)

theorem even_marker_nonzero (ho : Odd RR) (i : ℕ) (hi : i≤2*t) (heven : i%2=0)
    (h0 : i≠0) (h1 : i≠2*t) (c : ZMod m) :
    ((i/2:ℕ):ZMod RR)*W.f c≠0 :=
  product_nonzero W _ (by omega) (by omega) c

theorem even_eq (ho : Odd RR) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hie : i%2=0) (hje : j%2=0) (c d : ZMod m)
    (he : evenTag B V W i c=evenTag B V W j d) : i=j ∧ (c=d ∨ (i=0 ∧ c=-d)) := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · subst i; subst j
    have hh := B.Ce c d (by simpa [evenTag] using hf)
    exact ⟨rfl,hh.elim Or.inl (fun hh => Or.inr ⟨rfl,hh⟩)⟩
  · subst i
    by_cases hj1 : j=2*t
    · exfalso
      exact B.CS _ _ (by simpa [evenTag,hj0,hj1] using hf)
    · exfalso
      exact even_marker_nonzero W ho j hj hje hj0 hj1 d (by simpa [evenTag,hj0,hj1] using hs.symm)
  · subst j
    by_cases hi1 : i=2*t
    · exfalso
      exact B.CS _ _ (by simpa [evenTag,hi0,hi1] using hf.symm)
    · exfalso
      exact even_marker_nonzero W ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hi1] using hs)
  · by_cases hi1 : i=2*t <;> by_cases hj1 : j=2*t
    · exact ⟨hi1.trans hj1.symm,Or.inl (B.Si (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf))⟩
    · exfalso
      exact even_marker_nonzero W ho j hj hje hj0 hj1 d (by simpa [evenTag,hi0,hj0,hi1,hj1] using hs.symm)
    · exfalso
      exact even_marker_nonzero W ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hj0,hi1,hj1] using hs)
    · have hc := V.inj (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf)
      subst d
      have he' : ((i/2:ℕ):ZMod RR)*W.f c=((j/2:ℕ):ZMod RR)*W.f c := by
        simpa [evenTag,hi0,hj0,hi1,hj1] using hs
      have hh := product_injective W (i/2) (j/2) (by omega) (by omega) c he'
      exact ⟨by omega,Or.inl rfl⟩

theorem even_neg_eq (ho : Odd RR) 
    (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hie : i%2=0) (hje : j%2=0) (c d : ZMod m)
    (he : evenTag B V W i c= -evenTag B V W j d) : i=j ∧ i=2*t ∧ c=-d := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · subst i; subst j
    exact False.elim (B.Cn _ _ (by simpa [evenTag] using hf))
  · subst i
    by_cases hj1 : j=2*t
    · exfalso
      have hh : B.C c= -B.S d := by simpa [evenTag,hj0,hj1] using hf
      exact B.CS c (-d) (by rwa [B.Sr])
    · exact False.elim (even_marker_nonzero W ho j hj hje hj0 hj1 d (by simpa [evenTag,hj0,hj1] using congrArg Neg.neg hs.symm))
  · subst j
    by_cases hi1 : i=2*t
    · exfalso
      have hh : B.C d= -B.S c := by simpa [evenTag,hi0,hi1] using (congrArg Neg.neg hf).symm
      exact B.CS d (-c) (by rwa [B.Sr])
    · exact False.elim (even_marker_nonzero W ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hi1] using hs))
  · by_cases hi1 : i=2*t <;> by_cases hj1 : j=2*t
    · refine ⟨hi1.trans hj1.symm,hi1,?_⟩
      apply B.Si
      rw [B.Sr]
      simpa [evenTag,hi0,hj0,hi1,hj1] using hf
    · exact False.elim (even_marker_nonzero W ho j hj hje hj0 hj1 d (by simpa [evenTag,hi0,hj0,hi1,hj1] using congrArg Neg.neg hs.symm))
    · exact False.elim (even_marker_nonzero W ho i hi hie hi0 hi1 c (by simpa [evenTag,hi0,hj0,hi1,hj1] using hs))
    · exact False.elim (V.noopp c d (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf))

theorem odd_eq (ho : Odd RR) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hio : i%2≠0) (hjo : j%2≠0) (c d : ZMod m)
    (he : oddTag B W i c=oddTag B W j d) : i=j ∧ c=d := by
  have hc := B.Ui (congrArg Prod.fst he)
  subst d
  have hh := product_injective W (i/2) (j/2) (by omega) (by omega) c (congrArg Prod.snd he)
  exact ⟨by omega,rfl⟩

theorem odd_ne_neg (i j : ℕ) (c d : ZMod m) : oddTag B W i c≠ -oddTag B W j d := by
  intro he
  exact B.Un c d (congrArg Prod.fst he)

theorem base_eq (ho : Odd RR) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t) (hp : i%2=j%2)
    (c d : ZMod m) (he : base B V W i c=base B V W j d) : i=j ∧ (c=d ∨ (i=0 ∧ c=-d)) := by
  by_cases hie : i%2=0
  · have hje := hp.symm.trans hie
    exact even_eq B V W ho i j hi hj hie hje c d (by simpa [base,hie,hje] using congrArg Prod.fst he)
  · have hje : j%2≠0 := fun hh => hie (hp.trans hh)
    obtain ⟨hh,hc⟩ := odd_eq B W ho i j hi hj hie hje c d (by simpa [base,hie,hje] using congrArg Prod.snd he)
    exact ⟨hh,Or.inl hc⟩

theorem base_neg_eq (ho : Odd RR) 
    (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t) (hp : i%2=j%2)
    (c d : ZMod m) (he : base B V W i c= -base B V W j d) : i=j ∧ i=2*t ∧ c=-d := by
  by_cases hie : i%2=0
  · have hje := hp.symm.trans hie
    exact even_neg_eq B V W ho i j hi hj hie hje c d (by simpa [base,hie,hje] using congrArg Prod.fst he)
  · have hje : j%2≠0 := fun hh => hie (hp.trans hh)
    exact False.elim (odd_ne_neg B W i j c d (by simpa [base,hie,hje] using congrArg Prod.snd he))

theorem base_zero (ho : Odd RR) (ht : 0<t) (i : ℕ) (hi : i≤2*t) (c : ZMod m) :
    base B V W i c=0 ↔ i=2*t ∧ c=0 := by
  constructor
  · intro he
    by_cases hie : i%2=0
    · have hh := congrArg Prod.fst he
      have hf := congrArg Prod.fst hh
      have hs := congrArg Prod.snd hh
      by_cases hi0 : i=0
      · exact False.elim (B.C0 c (by simpa [base,evenTag,hie,hi0] using hf))
      · by_cases hi1 : i=2*t
        · exact ⟨hi1,(fun he : B.S c=0 => B.Si (he.trans B.S0.symm)) (by simpa [base,evenTag,hie,hi0,hi1] using hf)⟩
        · exact False.elim (even_marker_nonzero W ho i hi hie hi0 hi1 c (by simpa [base,evenTag,hie,hi0,hi1] using hs))
    · exact False.elim (B.U0 c (by simpa [base,oddTag,hie] using congrArg Prod.fst (congrArg Prod.snd he)))
  · rintro ⟨rfl,rfl⟩
    have ht0 : 2*t≠0 := by omega
    have he : (2*t)%2=0 := by omega
    have hzero := B.S0
    simp [base,evenTag,ht0,he,hzero]

theorem base_fibre (r : ℕ) (hp : Nat.Prime r) (hd : r∣m) (i : ℕ) (c : ZMod m) :
    ∑ l : Fin r,base B V W i (c+(l:ℕ) • ((m/r:ℕ):ZMod m))=0 := by
  by_cases hie : i%2=0
  · apply Prod.ext
    · apply Prod.ext
      · by_cases hi0 : i=0
        · simpa [base,evenTag,hie,hi0,Prod.fst_sum] using B.Cf r hp hd c
        · by_cases hi1 : i=2*t
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum] using B.Sf r hp hd c
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum] using V.fibre r hp hd c
      · by_cases hi0 : i=0
        · simp [base,evenTag,hie,hi0,Prod.fst_sum,Prod.snd_sum]
        · by_cases hi1 : i=2*t
          · simp [base,evenTag,hie,hi0,hi1,Prod.fst_sum,Prod.snd_sum]
          · simpa [base,evenTag,hie,hi0,hi1,Prod.fst_sum,Prod.snd_sum] using product_fibre W r hp hd (i/2) c
    · simp [base,hie,Prod.snd_sum]
  · apply Prod.ext
    · simp [base,hie,Prod.fst_sum]
    · apply Prod.ext
      · simpa [base,oddTag,hie,Prod.fst_sum,Prod.snd_sum] using B.Uf r hp hd c
      · simpa [base,oddTag,hie,Prod.snd_sum] using product_fibre W r hp hd (i/2) c

theorem base_reflected_fibre (r : ℕ) (hp : Nat.Prime r) (hd : r∣m) (i : ℕ) (c : ZMod m) :
    ∑ l : Fin r,base B V W i (-(c+(l:ℕ) • ((m/r:ℕ):ZMod m)))=0 := by
  exact reflected_fibre (base B V W i) r hp hd (base_fibre B V W r hp hd i) c

def pack (ho : Odd RR) (ht : 0<t) : Pack a m G H := {
  f := base B V W
  cosine := by intro c; simp [base,evenTag,B.Cr]
  sine := by
    intro c
    have ht0 : 2*t≠0 := by omega
    have he : (2*t)%2=0 := by omega
    simp [base,evenTag,ht0,he,B.Sr]
  zero_iff := base_zero B V W ho ht
  eq := base_eq B V W ho
  neg_eq := base_neg_eq B V W ho
  sector := by intro i hi c; by_cases he : i%2=0 <;> simp [base,he]
  fibre := fun i _ r hp hd c => base_fibre B V W r hp hd i c
  fibre_reflected := fun i _ r hp hd c => base_reflected_fibre B V W r hp hd i c
}
#print axioms even_eq
#print axioms base_neg_eq
#print axioms base_fibre
#print axioms pack
end CyclePilotDyadicMixedLargePack
