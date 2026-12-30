import CyclePilotEightfoldGeneric
/-! Uniform dyadic row folding. The quarter endpoints are the only
exceptional row types. No row enumeration depends on the dyadic order. -/
noncomputable section
namespace CyclePilotDyadicRows
open Finset
variable {t : ℕ} {C A : Type*} [AddCommGroup C] [AddCommGroup A]

structure Data (t : ℕ) (C A : Type*) [AddCommGroup C] [AddCommGroup A] where
  f : ℕ → C → A
  cosine : ∀ c, f 0 (-c)=f 0 c
  sine : ∀ c, f (2*t) (-c)=-f (2*t) c
  zero_iff : ∀ i≤2*t, ∀ c,f i c=0 ↔ i=2*t ∧ c=0
  eq : ∀ i j, i≤2*t → j≤2*t → i%2=j%2 → ∀ c d,
      f i c=f j d → i=j ∧ (c=d ∨ (i=0 ∧ c=-d))
  neg_eq : ∀ i j, i≤2*t → j≤2*t → i%2=j%2 → ∀ c d,
      f i c= -f j d → i=j ∧ i=2*t ∧ c=-d

variable (B : Data t C A)

def tag (r : ℕ) (c : C) : A :=
  if r<2*t then B.f r c
  else if r<4*t then -B.f (4*t-r) (-c)
  else if r<6*t then -B.f (r-4*t) c
  else B.f (8*t-r) (-c)

theorem row_cases (r : ℕ) (hr : r<8*t) :
  r<2*t ∨ (2*t≤r ∧ r<4*t) ∨ (4*t≤r ∧ r<6*t) ∨ (6*t≤r ∧ r<8*t) := by omega

theorem tag1 (r : ℕ) (hr : r<2*t) (c : C) : tag B r c=B.f r c := by simp [tag,hr]
theorem tag2 (r : ℕ) (hr : 2*t≤r ∧ r<4*t) (c : C) : tag B r c= -B.f (4*t-r) (-c) := by
  simp [tag,show ¬r<2*t by omega,hr.2]
theorem tag3 (r : ℕ) (hr : 4*t≤r ∧ r<6*t) (c : C) : tag B r c= -B.f (r-4*t) c := by
  simp [tag,show ¬r<2*t by omega,show ¬r<4*t by omega,hr.2]
theorem tag4 (r : ℕ) (hr : 6*t≤r ∧ r<8*t) (c : C) : tag B r c=B.f (8*t-r) (-c) := by
  simp [tag,show ¬r<2*t by omega,show ¬r<4*t by omega,show ¬r<6*t by omega]

theorem tag_half (r : ℕ) (hr : r<8*t) (c : C) :
    tag B ((r+4*t)%(8*t)) c=-tag B r c := by
  rcases row_cases r hr with h|h|h|h
  · rw [Nat.mod_eq_of_lt (by omega : r+4*t<8*t),tag3 B _ (by omega),tag1 B _ h]
    congr 2; omega
  · rw [Nat.mod_eq_of_lt (by omega : r+4*t<8*t),tag4 B _ (by omega),tag2 B _ h,neg_neg]
    rw [show 8*t-(r+4*t)=4*t-r by omega]
  · have hm : (r+4*t)%(8*t)=r-4*t := by
      rw [show r+4*t=(r-4*t)+8*t by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hm,tag1 B _ (by omega),tag3 B _ h,neg_neg]
  · have hm : (r+4*t)%(8*t)=r-4*t := by
      rw [show r+4*t=(r-4*t)+8*t by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [hm,tag2 B _ (by omega),tag4 B _ h]
    rw [show 4*t-(r-4*t)=8*t-r by omega]

theorem tag_reflect (r : ℕ) (hr : r<8*t) (c : C) :
    tag B (if r=0 then 0 else 8*t-r) (-c)=tag B r c := by
  have ht : 0<t := by omega
  by_cases h0 : r=0
  · subst r
    rw [if_pos rfl,tag1 B _ (by omega),tag1 B _ (by omega),B.cosine]
  rw [if_neg h0]
  by_cases h2 : r=2*t
  · rw [h2,tag4 B _ (by omega),tag2 B _ (by omega)]
    rw [show 8*t-(2*t)=6*t by omega,show 8*t-6*t=2*t by omega,show 4*t-2*t=2*t by omega,neg_neg,B.sine,neg_neg]
  by_cases h4 : r=4*t
  · rw [h4,show 8*t-4*t=4*t by omega,tag3 B _ (by omega),tag3 B _ (by omega),Nat.sub_self,B.cosine]
  by_cases h6 : r=6*t
  · rw [h6,tag2 B _ (by omega),tag4 B _ (by omega)]
    rw [show 4*t-(8*t-6*t)=2*t by omega,show 8*t-6*t=2*t by omega,neg_neg]
    exact (B.sine c).symm
  rcases row_cases r hr with h|h|h|h
  · rw [tag4 B _ (by omega),tag1 B _ h,neg_neg,show 8*t-(8*t-r)=r by omega]
  · rw [tag3 B _ (by omega),tag2 B _ h,show 8*t-r-4*t=4*t-r by omega]
  · rw [tag2 B _ (by omega),tag3 B _ h,neg_neg,show 4*t-(8*t-r)=r-4*t by omega]
  · rw [tag1 B _ (by omega),tag4 B _ h]

theorem tag_zero (r : ℕ) (hr : r<8*t) (c : C) :
    tag B r c=0 ↔ (r=2*t ∨ r=6*t) ∧ c=0 := by
  rcases row_cases r hr with h|h|h|h
  · rw [tag1 B _ h,B.zero_iff _ (by omega)]
    constructor <;> intro he <;> obtain ⟨he,hc⟩ := he <;> omega
  · rw [tag2 B _ h,neg_eq_zero,B.zero_iff _ (by omega),neg_eq_zero]
    constructor
    · rintro ⟨hi,hc⟩
      exact ⟨Or.inl (by omega),hc⟩
    · rintro ⟨hi,hc⟩
      constructor <;> omega
  · rw [tag3 B _ h,neg_eq_zero,B.zero_iff _ (by omega)]
    constructor <;> intro he <;> obtain ⟨he,hc⟩ := he <;> omega
  · rw [tag4 B _ h,B.zero_iff _ (by omega),neg_eq_zero]
    constructor
    · rintro ⟨hi,hc⟩
      exact ⟨Or.inr (by omega),hc⟩
    · rintro ⟨hi,hc⟩
      constructor <;> omega

theorem tag_collision (r s : ℕ) (hr : r<8*t) (hs : s<8*t) (hp : r%2=s%2)
    (c d : C) (he : tag B r c=tag B s d) :
      (r=s ∧ c=d) ∨ ((r+s=8*t ∨ r=0 ∧ s=0) ∧ c=-d) := by
  rcases row_cases r hr with h1|h2|h3|h4 <;> rcases row_cases s hs with h1'|h2'|h3'|h4'
  · rw [tag1 B _ h1,tag1 B _ h1'] at he
    have he' := he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (r) (s) (by omega) (by omega) (by omega) c d he'
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag1 B _ h1,tag2 B _ h2'] at he
    have he' := he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (r) (4*t-s) (by omega) (by omega) (by omega) c (-d) he'
    left
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag1 B _ h1,tag3 B _ h3'] at he
    have he' := he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (r) (s-4*t) (by omega) (by omega) (by omega) c d he'
    right
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag1 B _ h1,tag4 B _ h4'] at he
    have he' := he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (r) (8*t-s) (by omega) (by omega) (by omega) c (-d) he'
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag2 B _ h2,tag1 B _ h1'] at he
    have he' : B.f (4*t-r) (-c)= -B.f (s) d := by simpa using congrArg Neg.neg he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (4*t-r) (s) (by omega) (by omega) (by omega) (-c) d he'
    left
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag2 B _ h2,tag2 B _ h2'] at he
    have he' : B.f (4*t-r) (-c)=B.f (4*t-s) (-d) := neg_injective he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (4*t-r) (4*t-s) (by omega) (by omega) (by omega) (-c) (-d) he'
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag2 B _ h2,tag3 B _ h3'] at he
    have he' : B.f (4*t-r) (-c)=B.f (s-4*t) d := neg_injective he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (4*t-r) (s-4*t) (by omega) (by omega) (by omega) (-c) d he'
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag2 B _ h2,tag4 B _ h4'] at he
    have he' : B.f (4*t-r) (-c)= -B.f (8*t-s) (-d) := by simpa using congrArg Neg.neg he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (4*t-r) (8*t-s) (by omega) (by omega) (by omega) (-c) (-d) he'
    right
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag3 B _ h3,tag1 B _ h1'] at he
    have he' : B.f (r-4*t) c= -B.f (s) d := by simpa using congrArg Neg.neg he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (r-4*t) (s) (by omega) (by omega) (by omega) c d he'
    right
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag3 B _ h3,tag2 B _ h2'] at he
    have he' : B.f (r-4*t) c=B.f (4*t-s) (-d) := neg_injective he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (r-4*t) (4*t-s) (by omega) (by omega) (by omega) c (-d) he'
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag3 B _ h3,tag3 B _ h3'] at he
    have he' : B.f (r-4*t) c=B.f (s-4*t) d := neg_injective he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (r-4*t) (s-4*t) (by omega) (by omega) (by omega) c d he'
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag3 B _ h3,tag4 B _ h4'] at he
    have he' : B.f (r-4*t) c= -B.f (8*t-s) (-d) := by simpa using congrArg Neg.neg he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (r-4*t) (8*t-s) (by omega) (by omega) (by omega) c (-d) he'
    left
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag4 B _ h4,tag1 B _ h1'] at he
    have he' := he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (8*t-r) (s) (by omega) (by omega) (by omega) (-c) d he'
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag4 B _ h4,tag2 B _ h2'] at he
    have he' := he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (8*t-r) (4*t-s) (by omega) (by omega) (by omega) (-c) (-d) he'
    right
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag4 B _ h4,tag3 B _ h3'] at he
    have he' := he
    obtain ⟨hi,hq,hc⟩ := B.neg_eq (8*t-r) (s-4*t) (by omega) (by omega) (by omega) (-c) d he'
    left
    refine ⟨by omega,?_⟩
    first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
  · rw [tag4 B _ h4,tag4 B _ h4'] at he
    have he' := he
    obtain ⟨hi,hc|⟨hz,hc⟩⟩ := B.eq (8*t-r) (8*t-s) (by omega) (by omega) (by omega) (-c) (-d) he'
    · left
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
    · right
      refine ⟨by omega,?_⟩
      first | exact hc | simpa using congrArg Neg.neg hc | simpa using hc
#print axioms tag_half
#print axioms tag_reflect
#print axioms tag_zero
#print axioms tag_collision
end CyclePilotDyadicRows
