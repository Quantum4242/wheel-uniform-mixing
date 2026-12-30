import CyclePilotDyadicRows

/-! Fixed sixteenfold row packing: the two sectors share one group.
No extra row-indicator coordinate is required. -/
noncomputable section
namespace CyclePilotSixteenRows
open scoped BigOperators
open Finset CyclePilotDyadicRows
variable {m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]

structure Rows (m : ℕ) (A : Type*) [AddCommGroup A] where
  C : ZMod m → A
  S : ZMod m → A
  R : ZMod m → A
  Q : ZMod m → A
  Cr : ∀ x,C (-x)=C x
  Sr : ∀ x,S (-x)=-S x
  Ce : ∀ x y,C x=C y → x=y ∨ x=-y
  Cn : ∀ x y,C x≠ -C y
  Si : Function.Injective S
  S0 : S 0=0
  Ri : Function.Injective R
  Rn : ∀ x y,R x≠ -R y
  Qi : Function.Injective Q
  Qn : ∀ x y,Q x≠ -Q y
  CS : ∀ x y,C x≠S y
  CR : ∀ x y,C x≠R y ∧ C x≠ -R y
  RS : ∀ x y,R x≠S y
  RQ : ∀ x y,R x≠Q y ∧ R x≠ -Q y
  Cf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ x,∑ l : Fin p,C (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0
  Sf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ x,∑ l : Fin p,S (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0
  Rf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ x,∑ l : Fin p,R (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0
  Qf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ x,∑ l : Fin p,Q (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0

variable (B : Rows m A)
def row (i : ℕ) (x : ZMod m) : A×A :=
  match i with
  | 0 => (B.C x,0)
  | 1 => (0,B.R x)
  | 2 => (B.R x,0)
  | 3 => (0,B.Q x)
  | _ => (B.S x,0)

theorem C0 (x : ZMod m) : B.C x≠0 := fun h=>B.Cn x x (by rw [h,neg_zero])
theorem R0 (x : ZMod m) : B.R x≠0 := fun h=>B.Rn x x (by rw [h,neg_zero])
theorem Q0 (x : ZMod m) : B.Q x≠0 := fun h=>B.Qn x x (by rw [h,neg_zero])
theorem CSn (x y : ZMod m) : B.C x≠ -B.S y := by
  rw [← B.Sr]; exact B.CS x (-y)
theorem RSn (x y : ZMod m) : B.R x≠ -B.S y := by
  rw [← B.Sr]; exact B.RS x (-y)
theorem row_zero (i : ℕ) (hi : i≤4) (x : ZMod m) :
    row B i x=0 ↔ i=4 ∧ x=0 := by
  have hs : B.S x=0 ↔ x=0 := ⟨fun h=>B.Si (h.trans B.S0.symm),fun h=>by rw [h,B.S0]⟩
  interval_cases i <;> simp [row,C0,R0,Q0,hs]
theorem row_eq (i j : ℕ) (hi : i≤4) (hj : j≤4) (hp : i%2=j%2)
    (x y : ZMod m) (h : row B i x=row B j y) : i=j ∧ (x=y ∨ (i=0 ∧ x=-y)) := by
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  interval_cases i <;> interval_cases j <;> norm_num at hp
  all_goals simp [row] at hf hs ⊢
  · exact B.Ce x y hf
  · exact False.elim ((B.CR x y).1 hf)
  · exact False.elim (B.CS x y hf)
  · exact B.Ri hs
  · exact False.elim ((B.RQ x y).1 hs)
  · exact False.elim ((B.CR y x).1 hf.symm)
  · exact B.Ri hf
  · exact False.elim (B.RS x y hf)
  · exact False.elim ((B.RQ y x).1 hs.symm)
  · exact B.Qi hs
  · exact False.elim (B.CS y x hf.symm)
  · exact False.elim (B.RS y x hf.symm)
  · exact B.Si hf

theorem row_neg_eq (i j : ℕ) (hi : i≤4) (hj : j≤4) (hp : i%2=j%2)
    (x y : ZMod m) (h : row B i x= -row B j y) : i=j ∧ i=4 ∧ x=-y := by
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  interval_cases i <;> interval_cases j <;> norm_num at hp
  all_goals simp [row] at hf hs ⊢
  · exact B.Cn x y hf
  · exact (B.CR x y).2 hf
  · exact CSn B x y hf
  · exact B.Rn x y hs
  · exact (B.RQ x y).2 hs
  · exact (B.CR y x).2 (by simpa using congrArg Neg.neg hf.symm)
  · exact B.Rn x y hf
  · exact RSn B x y hf
  · exact (B.RQ y x).2 (by simpa using congrArg Neg.neg hs.symm)
  · exact B.Qn x y hs
  · exact CSn B y x (by simpa using congrArg Neg.neg hf.symm)
  · exact RSn B y x (by simpa using congrArg Neg.neg hf.symm)
  · exact B.Si (hf.trans (B.Sr y).symm)

theorem row_fibre (p : ℕ) (hp : Nat.Prime p) (hd : p∣m)
    (i : ℕ) (hi : i≤4) (x : ZMod m) :
    ∑ l : Fin p,row B i (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0 := by
  interval_cases i <;> apply Prod.ext <;>
    simp [row,Prod.fst_sum,Prod.snd_sum]
  all_goals first | simpa [nsmul_eq_mul] using B.Cf p hp hd x | simpa [nsmul_eq_mul] using B.Sf p hp hd x | simpa [nsmul_eq_mul] using B.Rf p hp hd x | simpa [nsmul_eq_mul] using B.Qf p hp hd x

def data : Data 2 (ZMod m) (A×A) where
  f := row B
  cosine := by intro x; simp [row,B.Cr]
  sine := by intro x; simp [row,B.Sr]
  zero_iff := row_zero B
  eq := row_eq B
  neg_eq := row_neg_eq B

#print axioms data
end CyclePilotSixteenRows
