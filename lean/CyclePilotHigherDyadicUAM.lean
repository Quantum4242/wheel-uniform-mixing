import CyclePilotDyadicLargeUAM
import CyclePilotSixteenUAM
/-! Unified exact physical theorem for every higher dyadic factor. -/
noncomputable section
namespace CyclePilotHigherDyadicUAM
variable {a h k : ℕ}
local notation "p" => (2*h+1)
local notation "NN" => (8*2^a*(p^k*p))
theorem finiteUniform_higher (hp : Nat.Prime p) (ha : 1≤a) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ tau ∈ T, 0 < tau) ∧
      (∀ tau ∈ T, 0 ≤ w tau) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod NN,
        (T.map (fun tau => w tau * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj tau i j))).sum =
          1 / (NN : ℕ) := by
  by_cases hh : a=1
  · subst a
    exact CyclePilotSixteenUAM.finiteUniform_sixteenfold (k:=k) hp
  · exact CyclePilotDyadicLargeUAM.finiteUniform_all_large (k:=k) hp (by omega)
#print axioms finiteUniform_higher
end CyclePilotHigherDyadicUAM
