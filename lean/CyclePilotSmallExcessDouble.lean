import CyclePilotExcessHasMargin
import CyclePilotSmallStartArithmetic

/-! Reduction of every mixed odd half-order to its small-excess cases.
This uses the general exact phase-block lift, not a finite census. -/
noncomputable section
namespace CyclePilotSmallExcessDouble
open CyclePilotRadical CyclePilotCoreFiniteRetarget CyclePilotExcessGeometry

/-- Finite phase margins are only needed for small-excess mixed orders;
prime-power physical existence is handled by the independent theorem. -/
def SmallMixedMargins (δ : ℝ) : Prop :=
  ∀ {m : ℕ} [NeZero m], Odd m → 3≤m → ¬Nat.Prime (radical m) →
    SmallExcess m → HasMargin m δ ∅

theorem mixed_margin_of_small (δ : ℝ) (hδ : 0≤δ) (hδ2 : δ≤1/2)
    (D : SmallMixedMargins δ) {m : ℕ} [NeZero m] (ho : Odd m)
    (hm : 3≤m) (hmp : ¬Nat.Prime (radical m)) : HasMargin m δ ∅ := by
  by_cases hl : 7≤excess m
  · have hr := radical_odd ho
    have h3 : 3≤radical m := by
      have h1 := radical_gt_one (show 1<m by omega)
      obtain ⟨k,hk⟩ := hr
      omega
    have H := D hr h3 (by rw [radical_idem]; exact hmp)
      (Or.inl (radical_excess_one m))
    exact excess_radical (by omega) ho hl hδ hδ2 H
  · have hs : SmallExcess m := by
      obtain ⟨k,hk⟩ := excess_odd ho
      unfold SmallExcess
      omega
    exact D ho hm hmp hs

/-- Mixed-order physical random-time uniformity from the small-excess
margin laws; the output is the actual matrix exponential. -/
theorem mixed_double_of_small (δ : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (D : SmallMixedMargins δ) {m : ℕ} [NeZero m] (ho : Odd m)
    (hm : 3≤m) (hmp : ¬Nat.Prime (radical m)) : residueLaw (2*m) :=
  (mixed_margin_of_small δ hδ.le hδ2 D ho hm hmp).physical hm ho hδ

/-- Simpler interface when the start theorem includes prime powers too. -/
theorem mixed_double_of_small_all (δ : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (D : ∀ {m : ℕ} [NeZero m], Odd m → 3≤m →
      (excess m=1 ∨ excess m=3 ∨ excess m=5) → HasMargin m δ ∅)
    {m : ℕ} [NeZero m] (ho : Odd m) (hm : 3≤m)
    (hmp : ¬Nat.Prime (radical m)) : residueLaw (2*m) :=
  mixed_double_of_small δ hδ hδ2 (fun h₁ h₂ _ h₃ => D h₁ h₂ h₃) ho hm hmp

#print axioms mixed_margin_of_small
#print axioms mixed_double_of_small
#print axioms mixed_double_of_small_all
end CyclePilotSmallExcessDouble
