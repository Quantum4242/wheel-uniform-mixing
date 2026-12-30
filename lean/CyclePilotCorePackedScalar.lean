import CyclePilotCorePackedRaw

namespace CyclePilotCorePacked
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate CyclePilotPackedOdd
variable {N Q : ℕ} [NeZero N] [NeZero Q]

def rawCount (N Q v width data r u : ℕ) : ℤ :=
  lsum (N/v) (fun k=>if digit N Q width data (r+v*k)=u then 1 else 0)

theorem rawCount_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ)
    (r : ZMod v) (u : ZMod Q) :
    rawCount N Q v width data r.val u.val =
      fastCountQ v (label (N:=N) (M:=Q) width data) r u := by
  unfold rawCount fastCountQ
  rw [lsum_eq_range]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>if label (N:=N) (M:=Q) width data ((r.val+v*k:ℕ):ZMod N)=u then (1:ℤ) else 0) (N/v)]
  apply sum_congr rfl
  intro k hk
  have h := rect_lt v (NeZero.pos v) hd (ZMod.val_lt r) (mem_range.mp hk)
  have he : digit N Q width data (r.val+v*k)=u.val ↔
      label (N:=N) (M:=Q) width data ((r.val+v*k:ℕ):ZMod N)=u := by
    rw [← packed_nat_val width data _ h,(ZMod.val_injective Q).eq_iff]
  simp only [he]

theorem neg_raw (u : ZMod Q) : (-u).val=(Q-u.val)%Q := by
  rw [ZMod.neg_val]
  by_cases h : u=0
  · simp [h]
  · rw [ite_eq_right h,Nat.mod_eq_of_lt]
    exact Nat.sub_lt (NeZero.pos Q) (ZMod.val_pos.mpr h)

def rawScalarBucket (N Q v width data : ℕ) (anom : Bool) : ℤ :=
  lsum v (fun r=>(Q:ℤ)*lsum Q (fun u=>rawCount N Q v width data r u*
    rawCount N Q v width data r (if anom then (Q-u)%Q else u)) - ((N/v:ℕ):ℤ)^2)

theorem rawScalarDiff_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ) :
    rawScalarBucket N Q v width data false = scalarBucket v id (label (N:=N) (M:=Q) width data) := by
  unfold rawScalarBucket scalarBucket
  rw [← sum_zmod_raw v]
  apply sum_congr rfl
  intro r hr
  rw [← sum_zmod_raw Q]
  simp only [Bool.false_eq_true,ite_false,id_eq]
  simp_rw [rawCount_eq v hd]

theorem rawScalarSum_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ) :
    rawScalarBucket N Q v width data true = scalarBucket v Neg.neg (label (N:=N) (M:=Q) width data) := by
  unfold rawScalarBucket scalarBucket
  rw [← sum_zmod_raw v]
  apply sum_congr rfl
  intro r hr
  rw [← sum_zmod_raw Q]
  simp only [ite_true]
  simp_rw [← neg_raw,rawCount_eq v hd]

variable {J : Type} [Fintype J]

def weightedRawScalar (N Q v width : ℕ) (data : J→ℕ) (W : J→ℤ) (anom : Bool) : ℤ :=
  ∑ a,W a*rawScalarBucket N Q v width (data a) anom

theorem scalarDiffTotal_raw (v : ℕ) (hv : v∈N.divisors) (width : ℕ) (data : J→ℕ) (W : J→ℤ) :
    scalarFastTotal v id (fun a=>label (N:=N) (M:=Q) width (data a)) W =
      weightedRawScalar N Q v width data W false := by
  have hp := Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  unfold scalarFastTotal
  rw [dite_eq_left hp]
  unfold scalarFast weightedRawScalar
  apply sum_congr rfl
  intro a ha
  rw [rawScalarDiff_eq v (Nat.dvd_of_mem_divisors hv)]

theorem scalarSumTotal_raw (v : ℕ) (hv : v∈N.divisors) (width : ℕ) (data : J→ℕ) (W : J→ℤ) :
    scalarFastTotal v Neg.neg (fun a=>label (N:=N) (M:=Q) width (data a)) W =
      weightedRawScalar N Q v width data W true := by
  have hp := Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  unfold scalarFastTotal
  rw [dite_eq_left hp]
  unfold scalarFast weightedRawScalar
  apply sum_congr rfl
  intro a ha
  rw [rawScalarSum_eq v (Nat.dvd_of_mem_divisors hv)]

#print axioms rawCount_eq
#print axioms neg_raw
#print axioms rawScalarDiff_eq
#print axioms rawScalarSum_eq
#print axioms scalarDiffTotal_raw
#print axioms scalarSumTotal_raw
end CyclePilotCorePacked
