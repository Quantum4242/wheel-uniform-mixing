import CyclePilotSixthOrbitPhysical

namespace CyclePilotSixthCertificate
open Finset
variable {N : ℕ} [NeZero N]

private theorem finEquiv_val (n : ℕ) [NeZero n] (k : Fin n) :
    (ZMod.finEquiv n k).val=k.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem finEquiv_symm_val (n : ℕ) [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val=x.val := by
  rw [← finEquiv_val n ((ZMod.finEquiv n).symm x),RingEquiv.apply_symm_apply]

/-- A residue bucket can be counted by scanning only its N/v members
rather than rescan all N vertices for each residue. -/
theorem bucketCount_fast (v : ℕ) [NeZero v] (hv : v∣N)
    (A : ZMod N → ZMod 6) (r : ZMod v) (a : ZMod 6) :
    bucketCount (ZMod.castHom hv (ZMod v)) A r a =
      ∑ k : Fin (N/v), if A ((r.val+v*k.val:ℕ):ZMod N)=a then 1 else 0 := by
  classical
  let e : Fin (N/v) × ZMod v ≃ ZMod N :=
    (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv v).symm.toEquiv).trans
      (finProdFinEquiv.trans ((finCongr (Nat.div_mul_cancel hv)).trans (ZMod.finEquiv N).toEquiv))
  have he (k : Fin (N/v)) (s : ZMod v) :
      e (k,s)=((s.val+v*k.val:ℕ):ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (e (k,s))]
    congr 1
    simp only [e,Equiv.trans_apply,Equiv.prodCongr_apply,
      RingEquiv.toEquiv_eq_coe,EquivLike.coe_coe,finEquiv_val,finCongr_apply,Fin.val_cast]
    change ((ZMod.finEquiv v).symm s).val + v*k.val = _
    rw [finEquiv_symm_val]
  have hcast (k : Fin (N/v)) (s : ZMod v) :
      ZMod.castHom hv (ZMod v) (e (k,s))=s := by
    rw [he,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
      ZMod.natCast_zmod_val]
  unfold bucketCount count
  rw [← e.sum_comp (fun x => if (ZMod.castHom hv (ZMod v) x,A x)=(r,a) then (1:ℤ) else 0)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k hk
  change (∑ s : ZMod v, if (ZMod.castHom hv (ZMod v) (e (k,s)), A (e (k,s)))=(r,a) then (1:ℤ) else 0) = _
  simp only [Prod.mk.injEq]
  simp_rw [hcast]
  simp_rw [he]
  rw [sum_eq_single r]
  · simp
  · intro s hs hne
    simp [hne]
  · simp

/-- Efficient bucket expression using actual residue-fibre indexing. -/
def fastCount (v : ℕ) [NeZero v] (A : ZMod N → ZMod 6) (r : ZMod v) (a : ZMod 6) : ℤ :=
  ∑ k : Fin (N/v), if A ((r.val+v*k.val:ℕ):ZMod N)=a then 1 else 0

def fastBucket (v : ℕ) [NeZero v] (A : ZMod N → ZMod 6) : ℤ :=
  ∑ r : ZMod v, ∑ u : ZMod 6, ∑ s : ZMod 6,
    fastCount v A r u * fastCount v A r s * cos2 (u-s)

theorem fastBucket_eq (v : ℕ) [NeZero v] (hv : v∣N) (A : ZMod N → ZMod 6) :
    fastBucket v A = ∑ h : ZMod N, if v∣h.val.gcd N then atomRow A h else 0 := by
  rw [gcd_class_sum A v,gcd_class_bucket v hv]
  unfold fastBucket
  simp_rw [bucketCount_fast v hv A]
  rfl

#print axioms bucketCount_fast
#print axioms fastBucket_eq
end CyclePilotSixthCertificate
