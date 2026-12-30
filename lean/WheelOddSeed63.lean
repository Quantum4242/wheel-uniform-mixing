import WheelSeedLaw
import WheelOddSeed63Data

noncomputable section
namespace WheelOddSeed63
open WheelSeedLaw WheelOddFamilies
theorem late (B:ℝ) (hB:0≤B) : lateLaw 63 B := by
  have hs : WheelPhaseLaw.q 63=(8:ℝ) :=
    WheelSquareBudget.square_q (by decide : 63+1=8^2)
  exact seed_lateLaw (by decide) (by decide) hs B hB f units gu g0 fibres w 88638336
    (by decide) mass (by decide) neg_cert

#print axioms late
end WheelOddSeed63
