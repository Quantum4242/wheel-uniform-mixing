import CyclePilotCoreMarginLaw
import CyclePilotTwiceOddMarginUAM
import CyclePilotCanonicalRadicalLift

noncomputable section
namespace CyclePilotCoreMargin
open scoped BigOperators
open CyclePilotTwiceOddPhase CyclePilotTwiceOddMarginUAM CyclePilotRadical
open Finset
variable {m : ℕ} [NeZero m] [NeZero (2*m)] {J : Type} [Fintype J]

/-- The distinguished marginal is needed for introducing further primes, not
for the final physical readout. Every strictly negative complex D/S law
already implies exact UAM on the doubled ordinary cycle. -/
theorem CoreMarginLaw.physical {δ : ℝ} {q : ℕ} (L : CoreMarginLaw m J δ q)
    (hm3 : 3≤m) (hm : Odd m) (hδ : 0<δ) : residueLaw (2*m) := by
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

#print axioms CoreMarginLaw.physical
end CyclePilotCoreMargin
