import CyclePilotCoreOrbitArithmetic

namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
variable {N : ℕ} [NeZero N]

def diff6 (x y : ZMod 6) : ℤ := cos2 (x-y)
def sum6 (x y : ZMod 6) : ℤ := cos2 (x+y)

theorem cos2_sum (u v : ZMod 6) :
    2*cos2 (u+v)=cos2 u*cos2 v - 3*sinScale u*sinScale v := by decide +revert

/-- Generic kernel pair identity, including the anomalous sum kernel. -/
theorem kernel_rows_pair {A B : Type*} [DecidableEq B] [AddCommGroup B]
    (b : ZMod N→+B) (K : A→A→ℤ) (t : ZMod N→A) :
    (∑ h,if b h=0 then kernelRow K t h else 0) =
      ∑ x : ZMod N,∑ y : ZMod N,if b x=b y then K (t y) (t x) else 0 := by
  classical
  calc
    _ = ∑ h : ZMod N,∑ x : ZMod N,if b h=0 then K (t (x+h)) (t x) else 0 := by
      apply sum_congr rfl
      intro h hh
      by_cases he : b h=0 <;> simp [he,kernelRow]
    _ = ∑ x : ZMod N,∑ h : ZMod N,if b h=0 then K (t (x+h)) (t x) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      apply Fintype.sum_equiv (Equiv.addLeft x)
      intro h
      change (if b h=0 then K (t (x+h)) (t x) else 0) =
        (if b x=b (x+h) then K (t (x+h)) (t x) else 0)
      rw [map_add]
      have he : b x=b x+b h ↔ b h=0 := by
        constructor
        · intro hh
          exact add_left_cancel (show b x+b h=b x+0 by rw [← hh,add_zero])
        · intro hh
          rw [hh,add_zero]
      simp only [he]

theorem kernel_row_bucket6 (v : ℕ) [NeZero v] (hv : v∣N)
    (K : ZMod 6→ZMod 6→ℤ) (t : ZMod N→ZMod 6) :
    aggregate v (kernelRow K t) =
      ∑ r : ZMod v,∑ u : ZMod 6,∑ s : ZMod 6,
        fastCount v t r u * fastCount v t r s * K s u := by
  classical
  let b := (ZMod.castHom hv (ZMod v)).toAddMonoidHom
  have hk (h : ZMod N) : b h=0 ↔ v∣Nat.gcd h.val N := by
    have he : b h=(h.val:ZMod v) := by
      change ZMod.castHom hv (ZMod v) h=_
      conv_lhs => rw [← ZMod.natCast_zmod_val h,map_natCast]
    rw [he,ZMod.natCast_eq_zero_iff,Nat.dvd_gcd_iff]
    simp [hv]
  unfold aggregate
  simp_rw [← hk]
  rw [kernel_rows_pair]
  let c : ZMod N→ZMod v×ZMod 6 := fun x=>(b x,t x)
  let F : ZMod v×ZMod 6→ZMod v×ZMod 6→ℤ :=
    fun r s=>if r.1=s.1 then K s.2 r.2 else 0
  change ∑ x,∑ y,F (c x) (c y)=_
  rw [pair_by_count]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro u hu
  rw [sum_eq_single r]
  · have hc (u : ZMod 6) : count c (r,u)=fastCount v t r u := by
      change bucketCount (ZMod.castHom hv (ZMod v)) t r u=_
      rw [bucketCount_fast]
      rfl
    simp only [F,ite_true,hc]
  · intro s hs hne
    simp [F,Ne.symm hne]
  · simp

/-- Twice the anomalous kernel sum, using the same two linear scans
as the ordinary squared-magnitude bucket, but real square minus 3 imaginary scale square. -/
def fastSumBucket2 (v : ℕ) [NeZero v] (t : ZMod N→ZMod 6) : ℤ :=
  ∑ r : ZMod v,((residueReal v t r)^2-3*(residueImag v t r)^2)

theorem fastSumBucket2_eq (v : ℕ) [NeZero v] (hv : v∣N) (t : ZMod N→ZMod 6) :
    fastSumBucket2 v t=2*aggregate v (kernelRow sum6 t) := by
  rw [kernel_row_bucket6 v hv]
  unfold fastSumBucket2
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  have hre : residueReal v t r=∑ u,fastCount v t r u*cos2 u :=
    sum_by_count (fun k : Fin (N/v)=>t ((r.val+v*k.val:ℕ):ZMod N)) cos2
  have him : residueImag v t r=∑ u,fastCount v t r u*sinScale u :=
    sum_by_count (fun k : Fin (N/v)=>t ((r.val+v*k.val:ℕ):ZMod N)) sinScale
  rw [hre,him,pow_two,pow_two,sum_mul_sum,sum_mul_sum]
  simp_rw [mul_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s hs
  unfold sum6
  rw [show 2*(fastCount v t r u*fastCount v t r s*cos2 (s+u)) =
      fastCount v t r u*fastCount v t r s*(2*cos2 (s+u)) by ring,cos2_sum]
  ring

variable {J : Type*} [Fintype J]

def fastDiff6 (v : ℕ) [NeZero v] (t : J→ZMod N→ZMod 6) (W : J→ℤ) : ℤ :=
  ∑ a,W a*fastBucket2 v (t a)

def fastSum6 (v : ℕ) [NeZero v] (t : J→ZMod N→ZMod 6) (W : J→ℤ) : ℤ :=
  ∑ a,W a*fastSumBucket2 v (t a)

theorem fastDiff6_eq (v : ℕ) [NeZero v] (hv : v∣N) (t : J→ZMod N→ZMod 6) (W : J→ℤ) :
    fastDiff6 v t W=2*aggregate v (weightedRow diff6 t W) := by
  unfold fastDiff6
  rw [aggregate_weighted]
  simp_rw [fastBucket2_eq v hv]
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  change W a*(2*aggregate v (kernelRow diff6 (t a)))=_
  ring

theorem fastSum6_eq (v : ℕ) [NeZero v] (hv : v∣N) (t : J→ZMod N→ZMod 6) (W : J→ℤ) :
    fastSum6 v t W=2*aggregate v (weightedRow sum6 t W) := by
  unfold fastSum6
  rw [aggregate_weighted]
  simp_rw [fastSumBucket2_eq v hv]
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  ring

#print axioms cos2_sum
#print axioms kernel_rows_pair
#print axioms kernel_row_bucket6
#print axioms fastSumBucket2_eq
#print axioms fastDiff6_eq
#print axioms fastSum6_eq
end CyclePilotCoreMargin
