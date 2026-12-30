import CyclePilotSixthFactored

/-! Exact bucket factorization of character autocorrelations. This avoids
enumerating all pairs: count the six modular phase values in each
residue fibre, then multiply the small histograms. -/
namespace CyclePilotSixthCertificate
open Finset

section Buckets
variable {X Y B : Type*} [Fintype X] [Fintype Y] [Fintype B]
  [DecidableEq Y] [DecidableEq B]

def count (c : X → Y) (y : Y) : ℤ := ∑ x, if c x=y then 1 else 0

theorem sum_by_count (c : X → Y) (F : Y → ℤ) :
    ∑ x,F (c x) = ∑ y,count c y * F y := by
  unfold count
  simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp

theorem pair_by_count (c : X → Y) (F : Y → Y → ℤ) :
    ∑ x, ∑ y,F (c x) (c y) =
      ∑ r, ∑ s,count c r * count c s * F r s := by
  calc
    _ = ∑ x, ∑ s,count c s * F (c x) s := by
      apply sum_congr rfl
      intro x hx
      exact sum_by_count c (F (c x))
    _ = ∑ r,count c r * ∑ s,count c s * F r s :=
      sum_by_count c (fun r => ∑ s, count c s * F r s)
    _ = _ := by simp_rw [mul_sum,mul_assoc]

def bucketCount (b : X → B) (A : X → ZMod 6) (r : B) (u : ZMod 6) : ℤ :=
  count (fun x => (b x,A x)) (r,u)

/-- Exact pair correlation inside each residue bucket. Only 36 products
per residue, irrespective of the size of the original vertex set. -/
theorem pair_bucket (b : X → B) (A : X → ZMod 6) :
    (∑ x, ∑ y, if b x=b y then cos2 (A x-A y) else 0) =
      ∑ r, ∑ u, ∑ v,bucketCount b A r u * bucketCount b A r v * cos2 (u-v) := by
  classical
  let c : X → B × ZMod 6 := fun x => (b x,A x)
  let F : B × ZMod 6 → B × ZMod 6 → ℤ :=
    fun r s => if r.1=s.1 then cos2 (r.2-s.2) else 0
  change ∑ x,∑ y,F (c x) (c y) = _
  rw [pair_by_count]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro u hu
  rw [sum_eq_single r]
  · simp [F,bucketCount,c]
  · intro s hs hne
    simp [F,Ne.symm hne]
  · simp

end Buckets

section Subgroup
variable {N : ℕ} [NeZero N] {B : Type*} [Fintype B] [DecidableEq B] [AddCommGroup B]

omit [Fintype B] in
/-- The sum over a kernel of cyclic displacements equals the
within-residue pair sum. This is an exact finite reindexing. -/
theorem kernel_atomRows_pair (b : ZMod N →+ B) (A : ZMod N → ZMod 6) :
    (∑ h, if b h=0 then atomRow A h else 0) =
      ∑ x : ZMod N, ∑ y : ZMod N, if b x=b y then cos2 (A x-A y) else 0 := by
  classical
  calc
    _ = ∑ h : ZMod N, ∑ x : ZMod N, if b h=0 then cos2 (A (x+h)-A x) else 0 := by
      apply sum_congr rfl
      intro h hh
      by_cases he : b h=0 <;> simp [he,atomRow]
    _ = ∑ x : ZMod N, ∑ h : ZMod N, if b h=0 then cos2 (A (x+h)-A x) else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      apply Fintype.sum_equiv (Equiv.addLeft x)
      intro h
      change (if b h=0 then cos2 (A (x+h)-A x) else 0) =
        (if b x=b (x+h) then cos2 (A x-A (x+h)) else 0)
      rw [map_add]
      have he : b x=b x+b h ↔ b h=0 := by
        constructor
        · intro hh
          exact (add_left_cancel (show b x + b h = b x + 0 by rw [← hh,add_zero]))
        · intro hh
          rw [hh,add_zero]
      simp only [he]
      rw [show A x-A (x+h) = -(A (x+h)-A x) by ring, cos2_neg]

/-- The summed row correlation over a homomorphism kernel can be
computed using only six phase counts per residue bucket. -/
theorem kernel_atomRows_bucket (b : ZMod N →+ B) (A : ZMod N → ZMod 6) :
    (∑ h, if b h=0 then atomRow A h else 0) =
      ∑ r, ∑ u, ∑ v,bucketCount b A r u * bucketCount b A r v * cos2 (u-v) := by
  rw [kernel_atomRows_pair]
  exact pair_bucket b A

end Subgroup

section Aggregate
variable {N d : ℕ} [NeZero N] {J : Type*} [Fintype J]

/-- Aggregate integer row equations over any displacement subset by
interchanging the outer sums and using one table per phase. -/
theorem row_aggregate (f : ZMod N → Fin d → ZMod 6)
    (u : J → Fin d → ZMod 6) (W : J → ℤ) (D : ℤ)
    (A : J → ZMod N → ZMod 6) (hA : ∀ j x, A j x = dot (u j) (f x))
    (S : Finset (ZMod N)) :
    ∑ h ∈ S,row f u W D h =
      (∑ j,W j * (∑ h ∈ S,atomRow (A j) h)) + D*(∑ h ∈ S,zeroCount h) := by
  simp_rw [row_factored f u W D _ A hA, sum_add_distrib, ← mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum]

end Aggregate

section GcdClasses
variable {N : ℕ} [NeZero N]

def classAtomRows (A : ZMod N → ZMod 6) (g : ℕ) : ℤ :=
  ∑ h : ZMod N, if Nat.gcd h.val N=g then atomRow A h else 0

/-- Grouping displacements by gcd gives the divisor-zeta sums of
class correlations. -/
theorem gcd_class_sum (A : ZMod N → ZMod 6) (v : ℕ) :
    (∑ h : ZMod N, if v ∣ Nat.gcd h.val N then atomRow A h else 0) =
      ∑ g ∈ range (N+1), if v∣g then classAtomRows A g else 0 := by
  classical
  unfold classAtomRows
  calc
    _ = ∑ h : ZMod N, ∑ g ∈ range (N+1),
        if v∣g then (if Nat.gcd h.val N=g then atomRow A h else 0) else 0 := by
      apply sum_congr rfl
      intro h hh
      rw [sum_eq_single (Nat.gcd h.val N)]
      · simp
      · intro g hg hne
        simp [Ne.symm hne]
      · intro hbad
        exfalso
        apply hbad
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_right _ (Nat.pos_of_ne_zero (NeZero.ne N))))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro g hg
      by_cases hd : v∣g <;> simp [hd]

/-- Specializing the kernel bucket theorem to reduction modulo a positive
divisor v of N gives the exact divisor-zeta aggregate of the gcd rows. -/
theorem gcd_class_bucket (v : ℕ) [NeZero v] (hv : v∣N) (A : ZMod N → ZMod 6) :
    (∑ g ∈ range (N+1), if v∣g then classAtomRows A g else 0) =
      ∑ r : ZMod v, ∑ u, ∑ s,
        bucketCount (ZMod.castHom hv (ZMod v)) A r u *
          bucketCount (ZMod.castHom hv (ZMod v)) A r s * cos2 (u-s) := by
  let b := (ZMod.castHom hv (ZMod v)).toAddMonoidHom
  have hk (h : ZMod N) : b h = 0 ↔ v∣Nat.gcd h.val N := by
    have he : b h = (h.val : ZMod v) := by
      change ZMod.castHom hv (ZMod v) h = _
      conv_lhs => rw [← ZMod.natCast_zmod_val h, map_natCast]
    rw [he, ZMod.natCast_eq_zero_iff, Nat.dvd_gcd_iff]
    simp [hv]
  rw [← gcd_class_sum]
  simp_rw [← hk]
  exact kernel_atomRows_bucket b A

end GcdClasses

/-- The finite divisor-zeta transform is injective on a positive finite
set of possible gcd classes. This permits checking aggregated row
values instead of computing each displacement or each gcd class directly. -/
theorem divisor_zeta_injective (S : Finset ℕ) (hpos : ∀ s ∈ S, 0 < s)
    (f g : ℕ → ℤ)
    (hz : ∀ v ∈ S,
      (∑ d ∈ S, if v∣d then f d else 0) = ∑ d ∈ S, if v∣d then g d else 0) :
    ∀ v ∈ S, f v = g v := by
  classical
  intro v hv
  by_contra hne
  let bad := S.filter (fun d => f d ≠ g d)
  have hbad : bad.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hne⟩⟩
  let m := bad.max' hbad
  have hm : m ∈ bad := max'_mem bad hbad
  obtain ⟨hmS,hmne⟩ := mem_filter.mp hm
  have hs := hz m hmS
  have hdif : (∑ d ∈ S, if m∣d then f d-g d else 0) = 0 := by
    rw [← sub_eq_zero, ← sum_sub_distrib] at hs
    convert hs using 1
    apply sum_congr rfl
    intro d hd
    by_cases h : m∣d <;> simp [h]
  rw [sum_eq_single m] at hdif
  · simp at hdif
    exact hmne (sub_eq_zero.mp hdif)
  · intro b hb hbm
    by_cases hd : m∣b
    · have hlt : m<b := lt_of_le_of_ne (Nat.le_of_dvd (hpos b hb) hd) (Ne.symm hbm)
      have he : f b=g b := by
        by_contra hh
        have hb' : b ∈ bad := mem_filter.mpr ⟨hb,hh⟩
        exact (not_lt_of_ge (le_max' bad b hb')) hlt
      simp [hd,he]
    · simp [hd]
  · simp [hmS]

#print axioms gcd_class_bucket
#print axioms divisor_zeta_injective

#print axioms pair_by_count
#print axioms pair_bucket
#print axioms kernel_atomRows_bucket
#print axioms row_aggregate
end CyclePilotSixthCertificate
