import WheelPuncturedAggregate
import CyclePilotCorePackedScalar

namespace WheelPuncturedBuckets
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl
variable {N Q:ℕ} [NeZero N] [NeZero Q] {J:Type} [Fintype J]

def rawPoint (v width:ℕ) (data:J→ℕ) (W:J→ℤ) (K:ZMod Q→ZMod Q→ℤ) : ℤ :=
  ∑ a,W a*lsum N (fun h=>if v∣h.gcd N then
    K (label (M:=Q) width (data a) (h:ZMod N)) (label (M:=Q) width (data a) (0:ZMod N))
    else 0)

theorem rawPoint_eq (v width:ℕ) (data:J→ℕ) (W:J→ℤ) (K:ZMod Q→ZMod Q→ℤ) :
    rawPoint (N:=N) v width data W K =
      aggregate v (fun h:ZMod N=>∑ a,W a*K (label width (data a) h) (label width (data a) (0:ZMod N))) := by
  unfold aggregate rawPoint
  simp_rw [←sum_zmod_raw N,ZMod.natCast_zmod_val,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  split_ifs <;> simp_all

theorem aggregate_punct (v:ℕ) (K:ZMod Q→ZMod Q→ℤ) (t:J→ZMod N→ZMod Q) (W:J→ℤ) :
    aggregate v (weightedPunct K t W)=aggregate v (weightedRow K t W)-
      aggregate v (fun h=>∑ a,W a*K (t a h) (t a 0)) := by
  rw [show weightedPunct K t W=fun h=>weightedRow K t W h-∑ a,W a*K (t a h) (t a 0) from funext (weightedPunct_eq K t W),aggregate_sub]

def rawPunct6D (N v width:ℕ) (data:J→ℕ) (W:J→ℤ) [NeZero N] : ℤ :=
  weightedRaw6 N v width data W false-2*rawPoint (N:=N) v width data W diff6

def rawPunct6S (N v width:ℕ) (data:J→ℕ) (W:J→ℤ) [NeZero N] : ℤ :=
  weightedRaw6 N v width data W true-2*rawPoint (N:=N) v width data W sum6

theorem rawPunct6D_eq (v:ℕ) (hv:v∈N.divisors) (width:ℕ) (data:J→ℕ) (W:J→ℤ) :
    rawPunct6D N v width data W=2*aggregate v (weightedPunct diff6
      (fun a=>label (N:=N) (M:=6) width (data a)) W) := by
  have hp:=Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  have hd:=Nat.dvd_of_mem_divisors hv
  unfold rawPunct6D
  rw [←diffTotal_raw v hv width data W,fastDiff6Total,dif_pos hp,fastDiff6_eq v hd,
    rawPoint_eq,aggregate_punct]
  ring

theorem rawPunct6S_eq (v:ℕ) (hv:v∈N.divisors) (width:ℕ) (data:J→ℕ) (W:J→ℤ) :
    rawPunct6S N v width data W=2*aggregate v (weightedPunct sum6
      (fun a=>label (N:=N) (M:=6) width (data a)) W) := by
  have hp:=Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  have hd:=Nat.dvd_of_mem_divisors hv
  unfold rawPunct6S
  rw [←sumTotal_raw v hv width data W,fastSum6Total,dif_pos hp,fastSum6_eq v hd,
    rawPoint_eq,aggregate_punct]
  ring

def rawPunctQD (N Q v width:ℕ) (data:J→ℕ) (W:J→ℤ) [NeZero N] [NeZero Q] : ℤ :=
  weightedRawScalar N Q v width data W false-rawPoint (N:=N) v width data W (scalarKernel (Q:=Q) id)

def rawPunctQS (N Q v width:ℕ) (data:J→ℕ) (W:J→ℤ) [NeZero N] [NeZero Q] : ℤ :=
  weightedRawScalar N Q v width data W true-rawPoint (N:=N) v width data W (scalarKernel (Q:=Q) Neg.neg)

theorem rawPunctQD_eq (v:ℕ) (hv:v∈N.divisors) (width:ℕ) (data:J→ℕ) (W:J→ℤ) :
    rawPunctQD N Q v width data W=aggregate v (weightedPunct (scalarKernel (Q:=Q) id)
      (fun a=>label (N:=N) (M:=Q) width (data a)) W) := by
  have hp:=Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  have hd:=Nat.dvd_of_mem_divisors hv
  unfold rawPunctQD
  rw [←scalarDiffTotal_raw v hv width data W,scalarFastTotal,dif_pos hp,scalarFast_eq v hd,
    rawPoint_eq,aggregate_punct]

theorem rawPunctQS_eq (v:ℕ) (hv:v∈N.divisors) (width:ℕ) (data:J→ℕ) (W:J→ℤ) :
    rawPunctQS N Q v width data W=aggregate v (weightedPunct (scalarKernel (Q:=Q) Neg.neg)
      (fun a=>label (N:=N) (M:=Q) width (data a)) W) := by
  have hp:=Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  have hd:=Nat.dvd_of_mem_divisors hv
  unfold rawPunctQS
  rw [←scalarSumTotal_raw v hv width data W,scalarFastTotal,dif_pos hp,scalarFast_eq v hd,
    rawPoint_eq,aggregate_punct]

#print axioms rawPunct6D_eq
#print axioms rawPunct6S_eq
#print axioms rawPunctQD_eq
#print axioms rawPunctQS_eq
end WheelPuncturedBuckets
