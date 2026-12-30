import CyclePilotCorePackedScalar

namespace CyclePilotCorePacked
open Finset CyclePilotCoreMargin
variable {N : ℕ} [NeZero N] {J : Type} [Fintype J]

def weightedSquares (N v width : ℕ) (data : J→ℕ) (W : J→ℤ) (imag : Bool) : ℤ :=
  ∑ a,W a*lsum v (fun r=>
    (if imag then rawIm N v width (data a) r else rawRe N v width (data a) r)^2)

theorem weightedRaw6_split (v width : ℕ) (data : J→ℕ) (W : J→ℤ) (anom : Bool) :
    weightedRaw6 N v width data W anom =
      weightedSquares N v width data W false +
      (if anom then -3 else 3)*weightedSquares N v width data W true := by
  unfold weightedRaw6 rawSixthBucket weightedSquares
  simp_rw [lsum_eq_range,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  ring

/-- Check ordinary and anomalous moments by verifying weighted real and
scaled-imaginary square sums separately. This avoids rechecking both
linear scans for each of the two kernels. -/
theorem rows_from_squares (v : ℕ) (hv : v∈N.divisors) (width : ℕ)
    (data : J→ℕ) (W : J→ℤ) (den target : ℤ) (hden : 0<den)
    (hR : den*weightedSquares N v width data W false=target)
    (hI : 3*den*weightedSquares N v width data W true=target) :
    den*fastDiff6Total v (fun a=>CyclePilotPackedOdd.label (N:=N) (M:=6) width (data a)) W =
      2*target ∧
      fastSum6Total v (fun a=>CyclePilotPackedOdd.label (N:=N) (M:=6) width (data a)) W=0 := by
  rw [diffTotal_raw v hv,sumTotal_raw v hv,weightedRaw6_split,weightedRaw6_split]
  simp only [ite_true,ite_false,Bool.false_eq_true]
  constructor
  · linarith
  · have he : den*(weightedSquares N v width data W false+
          -3*weightedSquares N v width data W true)=0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left hden.ne'

#print axioms weightedRaw6_split
#print axioms rows_from_squares
end CyclePilotCorePacked
