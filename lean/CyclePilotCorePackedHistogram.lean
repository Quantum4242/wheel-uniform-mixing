import CyclePilotCorePackedScalar

namespace CyclePilotCorePacked
open Finset CyclePilotCoreMargin CyclePilotPackedOdd
variable {N Q : ℕ} [NeZero N] [NeZero Q]

def coeffSum (b q : ℕ) (f : ℕ→ℕ) : ℕ :=
  ∑ i∈Finset.range q,f i*b^i

theorem coeffSum_succ (b q : ℕ) (f : ℕ→ℕ) :
    coeffSum b (q+1) f = f 0+b*coeffSum b q (fun i=>f (i+1)) := by
  unfold coeffSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero,mul_one,pow_succ']
  have he (i : ℕ) : f (i+1)*(b*b^i)=b*(f (i+1)*b^i) := by ring
  simp_rw [he]
  rw [← mul_sum,add_comm]

/-- Exact digit recovery with no carries. This is generic finite base
arithmetic, not an additional external certificate assumption. -/
theorem coeff_digit (b q : ℕ) (hb : 0<b) (f : ℕ→ℕ)
    (hf : ∀ i<q,f i<b) (u : ℕ) (hu : u<q) :
    (coeffSum b q f / b^u)%b=f u := by
  induction q generalizing f u with
  | zero => omega
  | succ q ih =>
    rw [coeffSum_succ]
    cases u with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ u =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih (fun i=>f (i+1)) (fun i hi=>hf _ (by omega)) u (by omega)

def rawCountNat (N Q v width data r u : ℕ) : ℕ :=
  lsum (N/v) (fun k=>if digit N Q width data (r+v*k)=u then 1 else 0)

theorem rawCountNat_cast (N Q v width data r u : ℕ) :
    (rawCountNat N Q v width data r u:ℤ)=rawCount N Q v width data r u := by
  unfold rawCountNat rawCount
  rw [lsum_eq_range,lsum_eq_range,Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  split_ifs <;> simp

theorem rawCountNat_bound (N Q v width data r u : ℕ) :
    rawCountNat N Q v width data r u < N+1 := by
  unfold rawCountNat
  rw [lsum_eq_range]
  have h : (∑ k∈Finset.range (N/v),if digit N Q width data (r+v*k)=u then (1:ℕ) else 0) ≤
      ∑ k∈Finset.range (N/v),1 := by
    apply sum_le_sum
    intro k hk
    split_ifs <;> simp
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact Nat.lt_succ_of_le (h.trans (Nat.div_le_self _ _))

/-- Single integer histogram per residue: phase u contributes one to the
u-th base-(N+1) digit. Each count ≤N, so carries never occur. -/
def rawHistogram (N Q v width data r : ℕ) : ℕ :=
  lsum (N/v) (fun k=>(N+1)^digit N Q width data (r+v*k))

theorem rawHistogram_eq (N Q v width data r : ℕ) (hQ : 0<Q) :
    rawHistogram N Q v width data r =
      coeffSum (N+1) Q (rawCountNat N Q v width data r) := by
  unfold rawHistogram coeffSum rawCountNat
  simp_rw [lsum_eq_range,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  let d := digit N Q width data (r+v*k)
  have hd : d<Q := Nat.mod_lt _ hQ
  change (N+1)^d = ∑ i∈Finset.range Q,if d=i then (N+1)^i else 0
  rw [sum_eq_single d]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · exact fun h=>False.elim (h (mem_range.mpr hd))

def histDigit (N H u : ℕ) : ℤ := ((H/(N+1)^u)%(N+1):ℕ)

theorem histogram_digit (N Q v width data r u : ℕ) (hu : u<Q) :
    histDigit N (rawHistogram N Q v width data r) u =
      rawCount N Q v width data r u := by
  unfold histDigit
  rw [rawHistogram_eq N Q v width data r (by omega)]
  rw [coeff_digit (N+1) Q (by omega) (rawCountNat N Q v width data r)
    (fun i _=>rawCountNat_bound N Q v width data r i) u hu,rawCountNat_cast]

def histScalarBucket (N Q v width data : ℕ) (anom : Bool) : ℤ :=
  lsum v (fun r=>
    let H := rawHistogram N Q v width data r
    (Q:ℤ)*lsum Q (fun u=>histDigit N H u*
      histDigit N H (if anom then (Q-u)%Q else u)) - ((N/v:ℕ):ℤ)^2)

theorem histScalarBucket_eq (N Q v width data : ℕ) (hQ : 0<Q) (anom : Bool) :
    histScalarBucket N Q v width data anom=rawScalarBucket N Q v width data anom := by
  unfold histScalarBucket rawScalarBucket
  simp_rw [lsum_eq_range]
  apply sum_congr rfl
  intro r hr
  congr 1
  congr 1
  apply sum_congr rfl
  intro u hu
  have h : u<Q := mem_range.mp hu
  have h' : (if anom then (Q-u)%Q else u)<Q := by split_ifs <;> simp [Nat.mod_lt _ hQ,h]
  rw [histogram_digit _ _ _ _ _ _ _ h,histogram_digit _ _ _ _ _ _ _ h']

variable {J : Type} [Fintype J]

def weightedHistScalar (N Q v width : ℕ) (data : J→ℕ) (W : J→ℤ) (anom : Bool) : ℤ :=
  ∑ a,W a*histScalarBucket N Q v width (data a) anom

theorem weightedHistScalar_eq (v width : ℕ) (data : J→ℕ) (W : J→ℤ) (anom : Bool) :
    weightedHistScalar N Q v width data W anom=weightedRawScalar N Q v width data W anom := by
  unfold weightedHistScalar weightedRawScalar
  simp_rw [histScalarBucket_eq N Q v width _ (NeZero.pos Q)]

theorem scalarDiffTotal_hist (v : ℕ) (hv : v∈N.divisors) (width : ℕ) (data : J→ℕ) (W : J→ℤ) :
    scalarFastTotal v id (fun a=>label (N:=N) (M:=Q) width (data a)) W =
      weightedHistScalar N Q v width data W false := by
  rw [weightedHistScalar_eq,scalarDiffTotal_raw v hv]

theorem scalarSumTotal_hist (v : ℕ) (hv : v∈N.divisors) (width : ℕ) (data : J→ℕ) (W : J→ℤ) :
    scalarFastTotal v Neg.neg (fun a=>label (N:=N) (M:=Q) width (data a)) W =
      weightedHistScalar N Q v width data W true := by
  rw [weightedHistScalar_eq,scalarSumTotal_raw v hv]

#print axioms coeff_digit
#print axioms rawHistogram_eq
#print axioms histogram_digit
#print axioms histScalarBucket_eq
#print axioms scalarDiffTotal_hist
#print axioms scalarSumTotal_hist
end CyclePilotCorePacked
