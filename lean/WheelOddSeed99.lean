import WheelSeedLaw
import WheelOddSeed99Data

noncomputable section
namespace WheelOddSeed99
open WheelSeedLaw WheelOddFamilies
theorem late (B:ℝ) (hB:0≤B) : lateLaw 99 B := by
  have hs : WheelPhaseLaw.q 99=(10:ℝ) :=
    WheelSquareBudget.square_q (by decide : 99+1=10^2)
  exact seed_lateLaw (by decide) (by decide) hs B hB f units gu g0 fibres w 4713716400
    (by decide) mass (by decide) neg_cert

#print axioms late
end WheelOddSeed99
