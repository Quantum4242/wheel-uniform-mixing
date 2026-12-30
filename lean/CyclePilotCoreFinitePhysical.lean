import CyclePilotCoreMarginBlend
import CyclePilotCoreMarginPhysical

noncomputable section
namespace CyclePilotCoreFiniteRetarget
open scoped BigOperators
open CyclePilotTwiceOddPhase CyclePilotTwiceOddMarginUAM CyclePilotRadical
variable {m : ℕ} [NeZero m] [NeZero (2*m)] {J : Type} [Fintype J]

/-- The finite selected-power formulation used during prime induction
is sufficient for actual physical UAM as soon as its margin is positive. -/
theorem FiniteMarginLaw.physical {δ : ℝ} {powers : Finset ℤ}
    (L : FiniteMarginLaw m J δ powers) (hm3 : 3≤m) (hm : Odd m) (hδ : 0<δ) : residueLaw (2*m) := by
  apply finiteUniform_of_negative_margin hm3 hm L.phase L.legal L.weight L.nonneg L.mass δ hδ
  · intro h hh
    have he := congrArg Complex.re (L.difference h hh)
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.neg_re] at he
    simpa only [diffRow,dPair,Complex.mul_re] using he
  · intro h
    have he := congrArg Complex.re (L.anomalous h)
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] at he
    simpa only [sumRow,sPair,Complex.mul_re] using he

#print axioms FiniteMarginLaw.physical
end CyclePilotCoreFiniteRetarget
