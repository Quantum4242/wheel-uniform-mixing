import CyclePilotCoreMarginCertificate
import CyclePilotCoreScalarCertificate
import CyclePilotPackedOdd

set_option maxHeartbeats 1000000
namespace CyclePilotCorePacked
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate CyclePilotPackedOdd
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- Raw list-range arithmetic is fast in ordinary kernel reduction.
The bridge below proves that it is precisely the corresponding finite sum. -/
def lsum {A : Type*} [AddMonoid A] (n : ℕ) (f : ℕ→A) : A :=
  ((List.range n).map f).sum

theorem lsum_eq_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ→A) :
    lsum n f=∑ i∈Finset.range n,f i := by
  unfold lsum
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

private theorem zmod_fin_val (n : ℕ) [NeZero n] (k : Fin n) :
    (ZMod.finEquiv n k).val=k.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem sum_zmod_raw {A : Type*} [AddCommMonoid A] (n : ℕ) [NeZero n] (f : ℕ→A) :
    ∑ r : ZMod n,f r.val=lsum n f := by
  rw [← (ZMod.finEquiv n).toEquiv.sum_comp (fun r=>f r.val)]
  simp_rw [RingEquiv.toEquiv_eq_coe,EquivLike.coe_coe,zmod_fin_val]
  rw [Fin.sum_univ_eq_sum_range,lsum_eq_range]

/-- The same packed-distance label, now decoded with natural number
representatives. These are input data, not trusted external arithmetic. -/
def digit (N Q width data j : ℕ) : ℕ :=
  entry width data (min j (N-j)) % Q

theorem packed_val (width data : ℕ) (j : ZMod N) :
    (label (M:=Q) width data j).val=digit N Q width data j.val := by
  simp [label,distance,digit,ZMod.val_natCast]

theorem packed_nat_val (width data j : ℕ) (hj : j<N) :
    (label (M:=Q) width data (j:ZMod N)).val=digit N Q width data j := by
  rw [packed_val,ZMod.val_natCast_of_lt hj]

/-- Prime-fibre sum in pure natural arithmetic. -/
def rawFibre (N Q width data p j : ℕ) : ℕ :=
  lsum p (fun l=>digit N Q width data ((j+l*(N/p))%N))

theorem fibre_from_raw (width data p : ℕ)
    (hraw : ∀ j : Fin N,rawFibre N Q width data p j.val%Q=0)
    (j : ZMod N) :
    ∑ l : Fin p,label (M:=Q) width data (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  have he (l : Fin p) : label (M:=Q) width data (j+(l:ℕ) • ((N/p:ℕ):ZMod N)) =
      (digit N Q width data ((j.val+l.val*(N/p))%N):ZMod Q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (label (M:=Q) width data _),packed_val]
    rw [nsmul_eq_mul,← Nat.cast_mul,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
  simp_rw [he]
  rw [← Nat.cast_sum,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ=>digit N Q width data ((j.val+l*(N/p))%N)) p,← lsum_eq_range]
  exact hraw ⟨j.val,ZMod.val_lt j⟩

def rawCos2 (a : ℕ) : ℤ :=
  match a with | 0=>2 | 1=>1 | 2=>-1 | 3=>-2 | 4=>-1 | _=>1
def rawSin (a : ℕ) : ℤ :=
  match a with | 0=>0 | 1=>1 | 2=>1 | 3=>0 | 4=>-1 | _=>-1

def rawRe (N v width data r : ℕ) : ℤ :=
  lsum (N/v) (fun k=>rawCos2 (digit N 6 width data (r+v*k)))
def rawIm (N v width data r : ℕ) : ℤ :=
  lsum (N/v) (fun k=>rawSin (digit N 6 width data (r+v*k)))
def rawSixthBucket (N v width data : ℕ) (anom : Bool) : ℤ :=
  lsum v (fun r=>(rawRe N v width data r)^2 +
    (if anom then -3 else 3)*(rawIm N v width data r)^2)

theorem rect_lt (v : ℕ) (hv : 0<v) (hd : v∣N)
    {r k : ℕ} (hr : r<v) (hk : k<N/v) : r+v*k<N := by
  calc
    _ < v*(k+1) := by rw [Nat.mul_succ]; omega
    _ ≤ v*(N/v) := Nat.mul_le_mul_left _ (by omega)
    _ = N := Nat.mul_div_cancel' hd

theorem rawRe_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ) (r : ZMod v) :
    rawRe N v width data r.val=residueReal v (label (N:=N) (M:=6) width data) r := by
  unfold rawRe residueReal
  rw [lsum_eq_range]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>cos2 (label (N:=N) (M:=6) width data ((r.val+v*k:ℕ):ZMod N))) (N/v)]
  apply sum_congr rfl
  intro k hk
  have h := rect_lt v (NeZero.pos v) hd (ZMod.val_lt r) (mem_range.mp hk)
  unfold cos2 rawCos2
  rw [packed_nat_val width data _ h]
  rfl

theorem rawIm_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ) (r : ZMod v) :
    rawIm N v width data r.val=residueImag v (label (N:=N) (M:=6) width data) r := by
  unfold rawIm residueImag
  rw [lsum_eq_range]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>sinScale (label (N:=N) (M:=6) width data ((r.val+v*k:ℕ):ZMod N)))]
  apply sum_congr rfl
  intro k hk
  have h := rect_lt v (NeZero.pos v) hd (ZMod.val_lt r) (mem_range.mp hk)
  unfold sinScale rawSin
  rw [packed_nat_val width data _ h]
  rfl

theorem rawSixthDiff_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ) :
    rawSixthBucket N v width data false=fastBucket2 v (label (N:=N) (M:=6) width data) := by
  unfold rawSixthBucket fastBucket2
  rw [← sum_zmod_raw v]
  simp_rw [rawRe_eq v hd width data,rawIm_eq v hd width data]
  rfl

theorem rawSixthSum_eq (v : ℕ) [NeZero v] (hd : v∣N) (width data : ℕ) :
    rawSixthBucket N v width data true=fastSumBucket2 v (label (N:=N) (M:=6) width data) := by
  unfold rawSixthBucket fastSumBucket2
  rw [← sum_zmod_raw v]
  simp_rw [rawRe_eq v hd width data,rawIm_eq v hd width data]
  apply sum_congr rfl
  intro r hr
  simp only [Bool.true_eq,ite_true]
  ring


variable {J : Type} [Fintype J]

def weightedRaw6 (N v width : ℕ) (data : J→ℕ) (W : J→ℤ) (anom : Bool) : ℤ :=
  ∑ a,W a*rawSixthBucket N v width (data a) anom

theorem diffTotal_raw (v : ℕ) (hv : v∈N.divisors) (width : ℕ) (data : J→ℕ) (W : J→ℤ) :
    fastDiff6Total v (fun a=>label (N:=N) (M:=6) width (data a)) W =
      weightedRaw6 N v width data W false := by
  have hp := Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  unfold fastDiff6Total
  rw [dite_eq_left hp]
  unfold fastDiff6 weightedRaw6
  apply sum_congr rfl
  intro a ha
  rw [rawSixthDiff_eq v (Nat.dvd_of_mem_divisors hv)]

theorem sumTotal_raw (v : ℕ) (hv : v∈N.divisors) (width : ℕ) (data : J→ℕ) (W : J→ℤ) :
    fastSum6Total v (fun a=>label (N:=N) (M:=6) width (data a)) W =
      weightedRaw6 N v width data W true := by
  have hp := Nat.pos_of_mem_divisors hv
  letI : NeZero v := ⟨hp.ne'⟩
  unfold fastSum6Total
  rw [dite_eq_left hp]
  unfold fastSum6 weightedRaw6
  apply sum_congr rfl
  intro a ha
  rw [rawSixthSum_eq v (Nat.dvd_of_mem_divisors hv)]

#print axioms diffTotal_raw
#print axioms sumTotal_raw

#print axioms lsum_eq_range
#print axioms sum_zmod_raw
#print axioms fibre_from_raw
#print axioms rawSixthDiff_eq
#print axioms rawSixthSum_eq
end CyclePilotCorePacked
