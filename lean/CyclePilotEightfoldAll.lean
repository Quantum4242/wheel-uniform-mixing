import CyclePilotEightfoldSmallUAM
import CyclePilotEightfoldNarrow
import CyclePilotEightfoldTernary
/-! All odd-prime-power eightfold cycle orders, without a prime-size condition. -/
noncomputable section
namespace CyclePilotEightfoldAll
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotProductCharacters
open CyclePilotEightfoldSmallUAM
variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "N" => (8*(p^k*p))
theorem finiteUniform_all_eightfold (hp : Nat.Prime p) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (N : ℕ) := by
  classical
  by_cases hh : h=1
  · subst h
    exact finiteUniform_small (k:=k) CyclePilotEightfoldTernary.top hp (cyclicChar 9)
      (cyclicChar_sym 9) (cyclicChar_sep 9) (by simp [ZMod.card])
  · have h2 : 2≤h := by have := hp.two_le; omega
    let χB := prodChar (cyclicChar p) (cyclicChar 3)
    have hsym := prodChar_sym (cyclicChar p) (cyclicChar 3) (cyclicChar_sym p) (cyclicChar_sym 3)
    have hsep := prodChar_sep (cyclicChar p) (cyclicChar 3) (cyclicChar_sym p) (cyclicChar_sym 3)
      (cyclicChar_sep p) (cyclicChar_sep 3)
    exact finiteUniform_small (k:=k) (CyclePilotEightfoldNarrow.top hp h2) hp χB hsym hsep
      (by simp [ZMod.card,Fintype.card_prod,Nat.mul_comm])
#print axioms finiteUniform_all_eightfold
end CyclePilotEightfoldAll
