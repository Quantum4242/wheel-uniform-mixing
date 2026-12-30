import WheelAllBaseBridge
import WheelPuncturedSeed315Split
import WheelPuncturedSeed525Split

noncomputable section
namespace WheelAllBasePunctured
open WheelPuncturedAllRouting WheelPuncturedLargePrime WheelOddFamilies
theorem all_base : BasePunctured :=
  WheelAllBaseBridge.all_base
    (WheelAllBaseBridge.fromLaw WheelPuncturedSeed315.law (by norm_num))
    (WheelAllBaseBridge.fromLaw WheelPuncturedSeed525.law (by norm_num))

/-- Every wheel with at least three rim vertices except the four-rim wheel
has a finite positive uniform averaging law supported beyond any prescribed
nonnegative time, using at most half the rim size (rounded down) plus one
distinct observation times. -/
theorem all_positive {n:ℕ} [NeZero n] (hn:3≤n) (hne:n≠4) (B:ℝ) (hB:0≤B) : lateLaw n B :=
  WheelOnlySmallBaseRemains.all_positive all_base hn hne B hB

theorem all_late_iff {n:ℕ} [NeZero n] (hn:3≤n) (B:ℝ) (hB:0≤B) :
    lateLaw n B ↔ n≠4 :=
  WheelAllBaseBridge.all_late_iff
    (WheelAllBaseBridge.fromLaw WheelPuncturedSeed315.law (by norm_num))
    (WheelAllBaseBridge.fromLaw WheelPuncturedSeed525.law (by norm_num)) hn B hB

#print axioms all_base
#print axioms all_positive
#print axioms all_late_iff
end WheelAllBasePunctured
