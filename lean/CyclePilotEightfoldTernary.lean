import CyclePilotEightfoldSmall
/-! The ternary prime base needs a cyclic group of order nine rather than
a product of two ternary groups. All its top tables are kernel-checked. -/
noncomputable section
namespace CyclePilotEightfoldTernary
open CyclePilotEightfoldSmall
def C (a : ZMod 3) : ZMod 9 := if a=0 then 5 else 2
def U (a : ZMod 3) : ZMod 9 := if a=0 then 3 else if a=1 then 2 else 4
def S (a : ZMod 3) : ZMod 9 := if a=0 then 0 else if a=1 then 1 else -1
def top : Top 1 (ZMod 9) := {
  C := C
  U := U
  S := S
  C_reflect := by decide
  C_eq := by decide
  C_ne_neg := by decide
  U_inj := by intro a b; exact (by decide : ∀ a b : ZMod 3,U a=U b → a=b) a b
  S_inj := by intro a b; exact (by decide : ∀ a b : ZMod 3,S a=S b → a=b) a b
  S_neg := by decide
  S_zero := by decide
  C_ne_S := by decide
  U_ne_S := by decide
  C_sum := by decide
  U_sum := by decide
  S_sum := by decide
}
#print axioms top
end CyclePilotEightfoldTernary
