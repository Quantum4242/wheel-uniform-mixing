import CyclePilotSixteenLift
import CyclePilotDyadicMixedMask

/-! Three regular signed row classes: a seven-marker coordinate provides
three disjoint sign classes without changing the sector cardinality. -/
noncomputable section
namespace CyclePilotHighClass
open scoped BigOperators
open Finset CyclePilotSixteenRows CyclePilotSixteenLift CyclePilotResidueBlock CyclePilotEvenRoot
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]

structure HighRows (m : ℕ) (A : Type*) [AddCommGroup A] extends Rows m A where
  reg : Fin 3 → ZMod m → A
  reg0 : ∀ x,reg 0 x=R x
  reg_eq : ∀ j k x y,reg j x=reg k y → j=k ∧ x=y
  reg_neg : ∀ j k x y,reg j x≠ -reg k y
  reg_fibre : ∀ j p, Nat.Prime p → p∣m → ∀ x,
    ∑ l : Fin p,reg j (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0

def digit (j : Fin 3) : ZMod 7 := (j.val+1:ℕ)
theorem digit_inj : Function.Injective digit := by decide
theorem digit_noopp (j k : Fin 3) : digit j ≠ -digit k := by
  exact (by decide : ∀ j k : Fin 3,digit j≠ -digit k) j k

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

def liftHigh (B : Root N F) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N) :
    HighRows (M*N) ((F×ZMod 7)×ZMod M) := by
  classical
  let b := (M-1)/2
  have hM : M=2*b+1 := by obtain ⟨k,hk⟩ := hoM; dsimp [b]; omega
  let v := rootModMask (N:=N) M
  have hu := rootModMask_unit (N:=N) M hoM
  have hvf := rootModMask_fibre M hoN hsq
  let U : ZMod (M*N)→F×ZMod M := sineResidue b B.H v
  let W : ZMod (M*N)→ZMod 7 := CyclePilotMarkedSeven.centeredMask b B.d
  have hr : ∀ x,U (-x)= -U x := sineResidue_reflect b hM B.H v B.Href (rootModMask_reflect M)
  have hi : Function.Injective U := sineResidue_injective b B.H v B.Hinj hu
  have hw : ∀ x,W (-x)=W x := CyclePilotMarkedSeven.centeredMask_reflect b hM B.d B.dref
  have hn : ∀ x,W x≠0 := CyclePilotMarkedSeven.centeredMask_nonzero (M:=M) b B.d B.dn
  let R : Fin 3 → ZMod (M*N) → ((F×ZMod 7)×ZMod M) := fun j x=>(((U x).1,digit j*W x),(U x).2)
  refine {
    toRows := CyclePilotSixteenLift.lift B hoN hsq hoM hcover
    reg := R
    reg0 := ?_
    reg_eq := ?_
    reg_neg := ?_
    reg_fibre := ?_
  }
  · intro x
    change (((U x).1,digit 0*W x),(U x).2)=(((U x).1,W x),(U x).2)
    have hd : digit 0=1 := by decide
    rw [hd,one_mul]
  · intro j k x y he
    have hxy : x=y := hi (Prod.ext (congrArg (fun z=>z.1.1) he) (congrArg (fun z=>z.2) he))
    subst y
    have hd : digit j*W x=digit k*W x := congrArg (fun z=>z.1.2) he
    exact ⟨digit_inj (mul_right_cancel₀ (hn x) hd),rfl⟩
  · intro j k x y he
    have hxy : x= -y := hi ((Prod.ext (congrArg (fun z=>z.1.1) he) (congrArg (fun z=>z.2) he)).trans (hr y).symm)
    have hd : digit j*W x= -(digit k*W y) := congrArg (fun z=>z.1.2) he
    rw [hxy,hw,← neg_mul] at hd
    exact digit_noopp j k (mul_right_cancel₀ (hn y) hd)
  · intro j p hp hd x
    have hf := sineResidue_fibre b B.H v p (hcover p hp hd) (B.Hf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) x
    have hwf := CyclePilotMarkedSeven.centeredMask_fibre b B.d p (hcover p hp hd) (B.df p hp (hcover p hp hd)) x
    apply Prod.ext
    · apply Prod.ext
      · simpa [R,Prod.fst_sum] using congrArg Prod.fst hf
      · simp only [R,Prod.fst_sum,Prod.snd_sum,Prod.fst_zero,Prod.snd_zero,← mul_sum]
        rw [hwf,mul_zero]
    · simpa [R,Prod.snd_sum] using congrArg Prod.snd hf

#print axioms liftHigh
end CyclePilotHighClass
