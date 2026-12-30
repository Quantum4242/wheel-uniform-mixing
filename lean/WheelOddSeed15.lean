import WheelSeedLaw
import WheelOddSeed15Data

noncomputable section
namespace WheelOddSeed15
open WheelSeedLaw WheelOddFamilies
theorem late (B:ℝ) (hB:0≤B) : lateLaw 15 B := by
  have hs : WheelPhaseLaw.q 15=(4:ℝ) :=
    WheelSquareBudget.square_q (by decide : 15+1=4^2)
  exact seed_lateLaw (by decide) (by decide) hs B hB f units gu g0 fibres w 12672
    (by decide) mass (by decide) neg_cert

#print axioms late
end WheelOddSeed15
