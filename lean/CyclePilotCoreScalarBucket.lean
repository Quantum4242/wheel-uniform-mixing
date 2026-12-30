import CyclePilotCoreMarginCertificate

namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
variable {N Q : ℕ} [NeZero N] [NeZero Q]

private theorem finEquiv_val (n : ℕ) [NeZero n] (k : Fin n) :
    (ZMod.finEquiv n k).val=k.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl
private theorem finEquiv_symm_val (n : ℕ) [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val=x.val := by
  rw [← finEquiv_val n ((ZMod.finEquiv n).symm x),RingEquiv.apply_symm_apply]

def fastCountQ (v : ℕ) [NeZero v] (t : ZMod N→ZMod Q) (r : ZMod v) (u : ZMod Q) : ℤ :=
  ∑ k : Fin (N/v),if t ((r.val+v*k.val:ℕ):ZMod N)=u then 1 else 0

theorem countQ_eq (v : ℕ) [NeZero v] (hv : v∣N)
    (t : ZMod N→ZMod Q) (r : ZMod v) (a : ZMod Q) :
    count (fun x=>((ZMod.castHom hv (ZMod v)) x,t x)) (r,a)=fastCountQ v t r a := by
  classical
  let e : Fin (N/v)×ZMod v ≃ ZMod N :=
    (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv v).symm.toEquiv).trans
      (finProdFinEquiv.trans ((finCongr (Nat.div_mul_cancel hv)).trans (ZMod.finEquiv N).toEquiv))
  have he (k : Fin (N/v)) (s : ZMod v) : e (k,s)=((s.val+v*k.val:ℕ):ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (e (k,s))]
    congr 1
    simp only [e,Equiv.trans_apply,Equiv.prodCongr_apply,RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe,finEquiv_val,finCongr_apply,Fin.val_cast]
    change ((ZMod.finEquiv v).symm s).val+v*k.val=_
    rw [finEquiv_symm_val]
  have hcast (k : Fin (N/v)) (s : ZMod v) : ZMod.castHom hv (ZMod v) (e (k,s))=s := by
    rw [he,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
  unfold count fastCountQ
  rw [← e.sum_comp (fun x=>if (ZMod.castHom hv (ZMod v) x,t x)=(r,a) then (1:ℤ) else 0)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k hk
  change (∑ s : ZMod v,if (ZMod.castHom hv (ZMod v) (e (k,s)),t (e (k,s)))=(r,a) then (1:ℤ) else 0)=_
  simp only [Prod.mk.injEq]
  simp_rw [hcast,he]
  rw [sum_eq_single r]
  · simp
  · intro s hs hne
    simp [hne]
  · simp

theorem kernel_row_bucketQ (v : ℕ) [NeZero v] (hv : v∣N)
    (K : ZMod Q→ZMod Q→ℤ) (t : ZMod N→ZMod Q) :
    aggregate v (kernelRow K t) =
      ∑ r : ZMod v,∑ u : ZMod Q,∑ s : ZMod Q,
        fastCountQ v t r u * fastCountQ v t r s * K s u := by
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
  let c : ZMod N→ZMod v×ZMod Q := fun x=>(b x,t x)
  let F : ZMod v×ZMod Q→ZMod v×ZMod Q→ℤ :=
    fun r s=>if r.1=s.1 then K s.2 r.2 else 0
  change ∑ x,∑ y,F (c x) (c y)=_
  rw [pair_by_count]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro u hu
  rw [sum_eq_single r]
  · have hc (u : ZMod Q) : count c (r,u)=fastCountQ v t r u := by
      exact countQ_eq v hv t r u
    simp only [F,ite_true,hc]
  · intro s hs hne
    simp [F,Ne.symm hne]
  · simp


def scalarKernel (f : ZMod Q→ZMod Q) (x y : ZMod Q) : ℤ :=
  (if x=f y then (Q:ℤ) else 0)-1

/-- Linear in N at fixed Q: count residue-phase bins and use one
permutation pairing per phase bin, with no quadratic pair scan. -/
def scalarBucket (v : ℕ) [NeZero v] (f : ZMod Q→ZMod Q) (t : ZMod N→ZMod Q) : ℤ :=
  ∑ r : ZMod v,((Q:ℤ)*(∑ u,fastCountQ v t r u*fastCountQ v t r (f u)) - ((N/v:ℕ):ℤ)^2)

theorem scalarBucket_eq (v : ℕ) [NeZero v] (hv : v∣N)
    (f : ZMod Q→ZMod Q) (t : ZMod N→ZMod Q) :
    scalarBucket v f t=aggregate v (kernelRow (scalarKernel f) t) := by
  rw [kernel_row_bucketQ v hv]
  unfold scalarBucket
  apply sum_congr rfl
  intro r hr
  let c := fastCountQ v t r
  have hc : ∑ u,c u=((N/v:ℕ):ℤ) := by
    simpa [c,fastCountQ,count] using
      (sum_by_count (fun k : Fin (N/v)=>t ((r.val+v*k.val:ℕ):ZMod N)) (fun _=>(1:ℤ))).symm
  have he (u : ZMod Q) : ∑ s,c u*c s*scalarKernel f s u =
      (Q:ℤ)*(c u*c (f u)) - ∑ s,c u*c s := by
    unfold scalarKernel
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib]
    congr 1
    rw [sum_eq_single (f u)]
    · simp
      ring
    · intro b hb hne
      simp [hne]
    · simp
  change (Q:ℤ)*(∑ u,c u*c (f u))-((N/v:ℕ):ℤ)^2=∑ u,∑ s,c u*c s*scalarKernel f s u
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_mul_sum,hc,pow_two]

variable {J : Type} [Fintype J]

def scalarFast (v : ℕ) [NeZero v] (f : ZMod Q→ZMod Q)
    (t : J→ZMod N→ZMod Q) (W : J→ℤ) : ℤ :=
  ∑ a,W a*scalarBucket v f (t a)

theorem scalarFast_eq (v : ℕ) [NeZero v] (hv : v∣N) (f : ZMod Q→ZMod Q)
    (t : J→ZMod N→ZMod Q) (W : J→ℤ) :
    scalarFast v f t W=aggregate v (weightedRow (scalarKernel f) t W) := by
  unfold scalarFast
  rw [aggregate_weighted]
  simp_rw [scalarBucket_eq v hv]

#print axioms countQ_eq
#print axioms kernel_row_bucketQ
#print axioms scalarBucket_eq
#print axioms scalarFast_eq
end CyclePilotCoreMargin
