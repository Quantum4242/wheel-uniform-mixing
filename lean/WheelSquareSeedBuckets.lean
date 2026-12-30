import WheelSquareEvenSeedLaw
import CyclePilotCoreScalarBucket

namespace WheelSquareSeedBuckets
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelSeedReadout WheelOddGridTrace
variable {n s:ℕ} [NeZero n] [NeZero s]

def K (x y:ZMod (4*s)) : ℤ := trace (x-y)

def edgeTerm (t:ZMod n→ZMod (4*s)) (d:ZMod n) : ℤ :=
  K (t d) (t 0)+if d=0 then 0 else K (t 0) (t (-d))

theorem lag_split (f:ZMod n→ZMod (4*s)) (d:ZMod n) :
    lagInt f d=(s:ℤ)*kernelRow K (vtag f) d-((s:ℤ)-1)*edgeTerm (vtag f) d := by
  classical
  unfold lagInt kernelRow
  have he (j:ZMod n) :
      (if j=0∨j+d=0 then 1 else (s:ℤ))*trace (vtag f (j+d)-vtag f j)=
        (s:ℤ)*K (vtag f (j+d)) (vtag f j)-
          ((s:ℤ)-1)*(if j=0∨j+d=0 then K (vtag f (j+d)) (vtag f j) else 0) := by
    by_cases h:j=0∨j+d=0 <;> simp [K,h] <;> ring
  simp_rw [he,sum_sub_distrib,←mul_sum]
  congr 2
  unfold edgeTerm
  by_cases hd:d=0
  · subst d
    simp only [add_zero,or_self,ite_true,add_zero]
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · have hnd : -d≠0 := by simpa using hd
    have hcond (j:ZMod n) : j=0∨j+d=0 ↔ j=0∨j= -d := by
      rw [eq_neg_iff_add_eq_zero]
    simp_rw [hcond]
    have hsplit (j:ZMod n) :
      (if j=0∨j= -d then K (vtag f (j+d)) (vtag f j) else 0)=
      (if j=0 then K (vtag f (j+d)) (vtag f j) else 0)+
      (if j= -d then K (vtag f (j+d)) (vtag f j) else 0) := by
      by_cases h0:j=0
      · subst j
        simp [hd,hnd]
      · by_cases h1:j= -d <;> simp [h0,h1,hd,hnd]
    simp_rw [hsplit,sum_add_distrib]
    rw [sum_eq_single (0:ZMod n),sum_eq_single (-d)]
    · simp [hd]
    · intro j _ hj; simp [hj]
    · simp
    · intro j _ hj; simp [hj]
    · simp

/-- Trace kernel on the square-clock odd grids is a difference of two
Kronecker kernels. One residue histogram suffices. -/
def fast (v:ℕ) [NeZero v] (t:ZMod n→ZMod (4*s)) : ℤ :=
  ∑ r:ZMod v,∑ u:ZMod (4*s),fastCountQ v t r u*
      (fastCountQ v t r u-fastCountQ v t r (u+(2*s:ℕ)))

theorem fast_eq (v:ℕ) [NeZero v] (hv:v∣n) (t:ZMod n→ZMod (4*s)) :
    fast v t=aggregate v (kernelRow K t) := by
  rw [kernel_row_bucketQ v hv]
  unfold fast
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro u _
  let c:=fastCountQ v t r
  have hn : (2*s:ℕ)<4*s := by have := NeZero.pos s; omega
  have hne : ((2*s:ℕ):ZMod (4*s))≠0 := by
    intro he
    have hh:=congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hn,ZMod.val_zero] at hh
    have := NeZero.pos s
    omega
  have hK (a:ZMod (4*s)) : K a u=(if a=u then 1 else 0)-(if a=u+(2*s:ℕ) then 1 else 0) := by
    unfold K trace
    simp only [sub_eq_zero,sub_eq_iff_eq_add,add_comm ((2*s:ℕ):ZMod (4*s))]
    by_cases he:a=u
    · subst a; push_cast at hne; simp [hne]
    · simp [he]
      split <;> norm_num
  simp_rw [hK,mul_sub,sum_sub_distrib]
  have h1 : (∑ a:ZMod (4*s),c u*c a*(if a=u then (1:ℤ) else 0))=c u*c u := by simp
  have h2 : (∑ a:ZMod (4*s),c u*c a*(if a=u+(2*s:ℕ) then (1:ℤ) else 0))=c u*c (u+(2*s:ℕ)) := by simp
  change c u*c u-c u*c (u+(2*s:ℕ))=_
  rw [h1,h2]

def fastLag (v:ℕ) [NeZero v] (f:ZMod n→ZMod (4*s)) : ℤ :=
  (s:ℤ)*fast v (vtag f)-((s:ℤ)-1)*aggregate v (edgeTerm (vtag f))

theorem fastLag_eq (v:ℕ) [NeZero v] (hv:v∣n) (f:ZMod n→ZMod (4*s)) :
    fastLag v f=aggregate v (lagInt f) := by
  unfold fastLag
  rw [fast_eq v hv]
  rw [show lagInt f = fun d => (s:ℤ)*kernelRow K (vtag f) d-((s:ℤ)-1)*edgeTerm (vtag f) d from funext (lag_split f)]
  rw [aggregate_sub,aggregate_mul,aggregate_mul]
#print axioms fastLag_eq
end WheelSquareSeedBuckets
