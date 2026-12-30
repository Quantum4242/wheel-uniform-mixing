import CyclePilotSixthBuckets

/-! A thin divisor-only aggregate readout. The terminal gcd class N
contains only displacement zero; checked divisor-zeta sums therefore
certify all other gcd class sums vanish. -/
namespace CyclePilotSixthCertificate
open Finset
variable {N : ℕ} [NeZero N]

def classSum (F : ZMod N → ℤ) (g : ℕ) : ℤ :=
  ∑ h : ZMod N, if Nat.gcd h.val N=g then F h else 0

theorem classSum_zero_of_not_dvd (F : ZMod N → ℤ) (g : ℕ) (hg : ¬g∣N) :
    classSum F g = 0 := by
  unfold classSum
  apply sum_eq_zero
  intro h hh
  have he : Nat.gcd h.val N ≠ g := fun he => hg (he ▸ Nat.gcd_dvd_right h.val N)
  simp [he]

/-- Restrict class sums to actual divisors without scanning range(N+1)
in the certificate statement. -/
theorem class_zeta (F : ZMod N → ℤ) (v : ℕ) :
    (∑ g ∈ N.divisors, if v∣g then classSum F g else 0) =
      ∑ h : ZMod N, if v∣Nat.gcd h.val N then F h else 0 := by
  classical
  unfold classSum
  calc
    _ = ∑ g ∈ N.divisors, ∑ h : ZMod N,
        if v∣g then (if Nat.gcd h.val N=g then F h else 0) else 0 := by
      apply sum_congr rfl
      intro g hg
      by_cases he : v∣g <;> simp [he]
    _ = ∑ h : ZMod N, ∑ g ∈ N.divisors,
        if v∣g then (if Nat.gcd h.val N=g then F h else 0) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      rw [sum_eq_single (Nat.gcd h.val N)]
      · simp
      · intro g hg hne
        simp [Ne.symm hne]
      · intro hg
        exfalso
        exact hg (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne N⟩)

theorem gcd_class_bucket_divisors (v : ℕ) [NeZero v] (hv : v∣N)
    (A : ZMod N → ZMod 6) :
    (∑ g ∈ N.divisors, if v∣g then classAtomRows A g else 0) =
      ∑ r : ZMod v, ∑ u, ∑ s,
        bucketCount (ZMod.castHom hv (ZMod v)) A r u *
          bucketCount (ZMod.castHom hv (ZMod v)) A r s * cos2 (u-s) := by
  change (∑ g ∈ N.divisors, if v∣g then classSum (atomRow A) g else 0) = _
  rw [class_zeta, gcd_class_sum A v]
  exact gcd_class_bucket v hv A

/-- Verify one kernel aggregate per divisor. If they all equal the
same terminal constant C, every gcd class other than N sums to zero. -/
theorem class_sums_of_constant_aggregates (F : ZMod N → ℤ) (C : ℤ)
    (hagg : ∀ v ∈ N.divisors,
      (∑ h : ZMod N, if v∣Nat.gcd h.val N then F h else 0)=C) :
    ∀ g ∈ N.divisors, classSum F g = if g=N then C else 0 := by
  classical
  let T (g : ℕ) : ℤ := if g=N then C else 0
  apply divisor_zeta_injective N.divisors (fun d hd => Nat.pos_of_mem_divisors hd)
    (classSum F) T
  intro v hv
  rw [class_zeta, hagg v hv]
  have hdiv := Nat.dvd_of_mem_divisors hv
  rw [sum_eq_single N]
  · simp [T,hdiv]
  · intro b hb hne
    simp [T,hne]
  · intro hn
    exact (hn (Nat.mem_divisors_self N (NeZero.ne N))).elim

#print axioms class_zeta
#print axioms gcd_class_bucket_divisors
#print axioms class_sums_of_constant_aggregates
end CyclePilotSixthCertificate
