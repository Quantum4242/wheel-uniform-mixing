import CyclePilotRelation
import CyclePilotRelationSoundness

/-!
# Explicit omitted-digit reduction for cycle roots and labels

The local relation is an actual finite sum equal to zero. No division by
the order of the label group is used.
-/

open scoped BigOperators
open Module Submodule

namespace CyclePilotReduction

/-- Delete digit zero and retain the positive digits. -/
def digitCoeff {p : ℕ} (i : Fin (p + 1)) (j : Fin p) : ℤ :=
  if i = 0 then -1 else if i = j.succ then 1 else 0

theorem digitCoeff_three_values {p : ℕ} (i : Fin (p + 1)) (j : Fin p) :
    digitCoeff i j = -1 ∨ digitCoeff i j = 0 ∨ digitCoeff i j = 1 := by
  unfold digitCoeff
  split_ifs <;> simp

/-- Exact one-axis deletion in an arbitrary additive abelian group. -/
theorem digit_reduce {p : ℕ} {A : Type*} [AddCommGroup A]
    (f : Fin (p + 1) → A) (hf : ∑ i, f i = 0) (i : Fin (p + 1)) :
    f i = ∑ j : Fin p, digitCoeff i j • f j.succ := by
  classical
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Fin.sum_univ_succ] at hf
    have h : f 0 = -∑ j : Fin p, f j.succ := eq_neg_iff_add_eq_zero.mpr hf
    simpa [digitCoeff, Finset.sum_neg_distrib] using h
  · simp [digitCoeff, Fin.succ_ne_zero]

/-- Two independent coordinate reductions compose multiplicatively. This
abstract step is reusable in an induction on the number of prime axes. -/
theorem product_reduce
    {I J B C A : Type*} [Fintype B] [Fintype C] [AddCommGroup A]
    (f : I → J → A) (eI : B → I) (eJ : C → J)
    (cI : I → B → ℤ) (cJ : J → C → ℤ)
    (hI : ∀ i j, f i j = ∑ b, cI i b • f (eI b) j)
    (hJ : ∀ i j, f i j = ∑ c, cJ j c • f i (eJ c))
    (i : I) (j : J) :
    f i j = ∑ b : B, ∑ c : C, (cI i b * cJ j c) • f (eI b) (eJ c) := by
  rw [hI i j]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hJ (eI b) j, Finset.smul_sum]
  simp_rw [smul_smul]

/-- Actual geometric fibre reduction at arbitrary offset: this is not
merely an assumed abstract label relation. -/
theorem primitive_digit_reduce
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q * (p + 1))) (r : ℕ)
    (i : Fin (p + 1)) :
    ζ ^ (r + q * (i : ℕ)) =
      ∑ j : Fin p, digitCoeff i j • ζ ^ (r + q * (j.succ : ℕ)) := by
  apply digit_reduce (f := fun i => ζ ^ (r + q * (i : ℕ))) (i := i)
  calc
    (∑ i : Fin (p + 1), ζ ^ (r + q * (i : ℕ))) =
        ∑ k ∈ Finset.range (p + 1), ζ ^ (r + q * k) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => ζ ^ (r + q * k)) (p + 1)
    _ = 0 := CyclePilotRelation.primitive_fiber_sum_zero
      (Nat.succ_lt_succ hp) hq hζ r

/-- Every first-φ power belongs to the span of the retained rectangular
root family. The cardinal condition is not needed for this reduction. -/
theorem retained_rectangular_span
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (q * (p + 1)))
    (j : Fin ((q * (p + 1)).totient)) :
    ζ ^ (j : ℕ) ∈ Submodule.span ℚ
      (Set.range (fun b : Fin q × Fin p => ζ ^ ((b.1 : ℕ) + q * (b.2.succ : ℕ)))) := by
  have hj : (j : ℕ) < q * (p + 1) :=
    lt_of_lt_of_le j.isLt (Nat.totient_le _)
  let r : Fin q := ⟨(j : ℕ) % q, Nat.mod_lt _ hq⟩
  let i : Fin (p + 1) := ⟨(j : ℕ) / q,
    (Nat.div_lt_iff_lt_mul hq).2 (by simpa [Nat.mul_comm] using hj)⟩
  have hsplit : (r : ℕ) + q * (i : ℕ) = (j : ℕ) :=
    Nat.mod_add_div _ _
  rw [← hsplit, primitive_digit_reduce hp hq hζ (r : ℕ) i]
  apply Submodule.sum_mem
  intro b hb
  have hm : ζ ^ ((r : ℕ) + q * (b.succ : ℕ)) ∈ Submodule.span ℚ
      (Set.range (fun b : Fin q × Fin p => ζ ^ ((b.1 : ℕ) + q * (b.2.succ : ℕ)))) :=
    Submodule.subset_span ⟨(r, b), rfl⟩
  exact zsmul_mem hm _

/-- For n=(p+1)^(k+1), p+1 prime, deleting digit zero gives an actual
independent retained family of phi(n) roots. -/
theorem prime_power_retained_independent
    {p k : ℕ} (hp : Nat.Prime (p + 1)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ ((p + 1) ^ (k + 1))) :
    LinearIndependent ℚ (fun b : Fin ((p + 1)^k) × Fin p =>
      ζ ^ ((b.1 : ℕ) + (p + 1)^k * (b.2.succ : ℕ))) := by
  have hp0 : 0 < p := by
    have := hp.two_le
    omega
  have hq : 0 < (p + 1)^k := pow_pos (Nat.succ_pos _) _
  have hcard : Fintype.card (Fin ((p + 1)^k) × Fin p) =
      ((p + 1)^(k + 1)).totient := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.totient_prime_pow_succ hp]
    simp
  apply CyclePilotRelation.retained_family_independent hζ (pow_pos (Nat.succ_pos _) _) _ hcard
  intro j
  have h' : IsPrimitiveRoot ζ ((p + 1)^k * (p + 1)) := by
    simpa only [pow_succ] using hζ
  exact retained_rectangular_span hp0 hq h' (Fin.cast (by rw [pow_succ]) j)

#print axioms digitCoeff_three_values
#print axioms digit_reduce
#print axioms product_reduce
#print axioms primitive_digit_reduce
#print axioms retained_rectangular_span
#print axioms prime_power_retained_independent

end CyclePilotReduction

