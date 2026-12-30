import CyclePilotCompactEightfoldPhysical
import CyclePilotFourfoldRoot15

/-! Compact mixed root15 packing into a group of cardinality 45.
All tables are validated by ordinary kernel decide. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotCompactEightfold
open CyclePilotSmallSigned CyclePilotProductCharacters CyclePilotRadical

abbrev F15 := ZMod 3×ZMod 5
def C15 (a : ZMod 15) : F15×ZMod 3 :=
  (![((0,4),2),((1,0),1),((2,1),1),((0,3),1),((2,0),1),((0,3),2),((0,0),1),((1,1),1),((1,1),1),((0,0),1),((0,3),2),((2,0),1),((0,3),1),((2,1),1),((1,0),1)] : Fin 15→F15×ZMod 3) ⟨a.val,ZMod.val_lt a⟩

theorem C15_fibre : ∀ p : ℕ,Nat.Prime p → p∣15 → ∀ a : ZMod 15,
    ∑ l : Fin p,C15 (a+(l:ℕ) • ((15/p:ℕ):ZMod 15))=0 :=
  fibre15 C15 (by decide) (by decide)

def data15 : RootData 15 F15 F15 where
  C := C15
  U := V15
  V := V15
  Cr := by decide
  Ce := by decide
  Cn := by decide
  Cm := by decide
  Ur := V15_reflect
  Ui := V15_inj
  U0 := V15_zero
  Vr := V15_reflect
  Vi := V15_inj
  Cf := C15_fibre
  Uf := V15_fibre
  Vf := V15_fibre

theorem finiteUniform_compact_root15 (M : ℕ) [NeZero M] [NeZero (M*15)] [NeZero (8*(M*15))]
    (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*15 → p∣15) :
    residueLaw (8*(M*15)) := by
  classical
  exact finiteUniform_compact_root (M:=M) (N:=15) data15 (by decide) (by decide)
    (by change Squarefree (3*5); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 5)];
        exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩)
    hoM hcover (by decide) (by decide) (by decide)
    (prodChar (cyclicChar 3) (cyclicChar 5)) (prodChar (cyclicChar 3) (cyclicChar 5))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 5))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 5))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 5) (cyclicChar_sep 3) (cyclicChar_sep 5))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 5) (cyclicChar_sep 3) (cyclicChar_sep 5))

theorem finiteUniform_eightfold_radical15 {m : ℕ} [NeZero m] [NeZero (8*m)]
    (ho : Odd m) (hr : radical m=15) : residueLaw (8*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*15) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  letI : NeZero (8*(excess m*15)) := ⟨by rw [hprod]; exact NeZero.ne (8*m)⟩
  have hcover : ∀ p : ℕ,Nat.Prime p → p∣excess m*15 → p∣15 := by
    intro p hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*n) hprod)
    (finiteUniform_compact_root15 (excess m) (excess_odd ho) hcover)

#print axioms data15
#print axioms finiteUniform_compact_root15
#print axioms finiteUniform_eightfold_radical15
end CyclePilotCompactEightfold

