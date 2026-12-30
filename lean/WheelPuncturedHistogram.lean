import WheelPuncturedBuckets
import CyclePilotCorePackedHistogram

namespace WheelPuncturedHistogram
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedBuckets
variable {N Q:ℕ} [NeZero N] [NeZero Q] {J:Type} [Fintype J]

def histPunctQD (N Q v width:ℕ) (data:J→ℕ) (W:J→ℤ) [NeZero N] [NeZero Q] : ℤ :=
  weightedHistScalar N Q v width data W false-rawPoint (N:=N) v width data W (scalarKernel (Q:=Q) id)

def histPunctQS (N Q v width:ℕ) (data:J→ℕ) (W:J→ℤ) [NeZero N] [NeZero Q] : ℤ :=
  weightedHistScalar N Q v width data W true-rawPoint (N:=N) v width data W (scalarKernel (Q:=Q) Neg.neg)

theorem histPunctQD_eq (v:ℕ) (hv:v∈N.divisors) (width:ℕ) (data:J→ℕ) (W:J→ℤ) :
    histPunctQD N Q v width data W=aggregate v (weightedPunct (scalarKernel (Q:=Q) id)
      (fun a=>label (N:=N) (M:=Q) width (data a)) W) := by
  unfold histPunctQD
  rw [weightedHistScalar_eq]
  exact rawPunctQD_eq v hv width data W

theorem histPunctQS_eq (v:ℕ) (hv:v∈N.divisors) (width:ℕ) (data:J→ℕ) (W:J→ℤ) :
    histPunctQS N Q v width data W=aggregate v (weightedPunct (scalarKernel (Q:=Q) Neg.neg)
      (fun a=>label (N:=N) (M:=Q) width (data a)) W) := by
  unfold histPunctQS
  rw [weightedHistScalar_eq]
  exact rawPunctQS_eq v hv width data W

#print axioms histPunctQD_eq
#print axioms histPunctQS_eq
end WheelPuncturedHistogram
