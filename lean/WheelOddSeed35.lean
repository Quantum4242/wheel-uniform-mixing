import WheelSeedLaw
import WheelOddSeed35Data

noncomputable section
namespace WheelOddSeed35
open WheelSeedLaw WheelOddFamilies
theorem late (B:ℝ) (hB:0≤B) : lateLaw 35 B := by
  have hs : WheelPhaseLaw.q 35=(6:ℝ) :=
    WheelSquareBudget.square_q (by decide : 35+1=6^2)
  exact seed_lateLaw (by decide) (by decide) hs B hB f units gu g0 fibres w 241488
    (by decide) mass (by decide) neg_cert

#print axioms late
end WheelOddSeed35
