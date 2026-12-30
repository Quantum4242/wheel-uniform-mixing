import WheelOddSeed15
import WheelOddSeed35
import WheelOddSeed63
import WheelOddSeed99
import WheelOddSquareLarge

noncomputable section
namespace WheelAllOdd
open WheelOddFamilies WheelOddSquareLarge

/-- Complete odd-wheel existence (rim order at least five).
Actual global probabilities, finite support bound, arbitrarily late
strictly positive distinct times, with no conjectural assumptions. -/
theorem all_odd {n:ℕ} [NeZero n] (hn:5≤n) (ho:Odd n)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases h15:n=15
  · exact (lateLaw_congr h15 B).mpr (WheelOddSeed15.late B hB)
  by_cases h35:n=35
  · exact (lateLaw_congr h35 B).mpr (WheelOddSeed35.late B hB)
  by_cases h63:n=63
  · exact (lateLaw_congr h63 B).mpr (WheelOddSeed63.late B hB)
  by_cases h99:n=99
  · exact (lateLaw_congr h99 B).mpr (WheelOddSeed99.late B hB)
  exact odd_except_four hn ho h15 h35 h63 h99 B hB

#print axioms all_odd
end WheelAllOdd
