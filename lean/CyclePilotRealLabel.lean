import CyclePilotPrimeLabel

/-!
Actual prime-power real spectral labels from symmetric integer root labels.
The proof duplicates each root word with its reflected word, then cancels
doubling in the integer label group. A finite-group label may subsequently
be obtained by any additive homomorphism.
-/

open scoped BigOperators

namespace CyclePilotReduction

def reflectExponent (n i : ℕ) : ℕ := if i = 0 then 0 else n - i

theorem reflectExponent_lt {n i : ℕ} (hi : i < n) :
    reflectExponent n i < n := by
  unfold reflectExponent
  split <;> omega

theorem reflectExponent_root_mul {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {i : ℕ} (hi : i < n) :
    ζ ^ i * ζ ^ reflectExponent n i = 1 := by
  by_cases h : i = 0
  · simp [h, reflectExponent]
  · rw [← pow_add]
    have hh : i + reflectExponent n i = n := by
      simp [reflectExponent, h]
      omega
    rw [hh, hζ.pow_eq_one]

/-- Natural exponent coordinates in the actual prime-power root table. -/
theorem prime_power_natural_root_label_preserved
    {p k : ℕ} (hp : Nat.Prime (p + 1)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ ((p + 1) ^ (k + 1)))
    {κ A : Type*} [Fintype κ] [AddCommGroup A]
    (f : ℕ → A) (hf : ∀ r < (p + 1)^k,
      ∑ l : Fin (p + 1), f (r + (p + 1)^k * (l : ℕ)) = 0)
    (i : κ → ℕ) (hi : ∀ j, i j < (p + 1)^(k+1)) (a : κ → ℤ)
    (hz : ∑ j, (a j : ℚ) • ζ ^ (i j) = 0) :
    ∑ j, a j • f (i j) = 0 := by
  let q := (p + 1)^k
  have hq : 0 < q := pow_pos (Nat.succ_pos _) _
  let r : κ → Fin q := fun j => ⟨i j % q, Nat.mod_lt _ hq⟩
  let l : κ → Fin (p + 1) := fun j =>
    ⟨i j / q, (Nat.div_lt_iff_lt_mul hq).2 (by
      simpa only [q, pow_succ, Nat.mul_comm] using hi j)⟩
  have hsplit (j : κ) : (r j : ℕ) + q * (l j : ℕ) = i j :=
    Nat.mod_add_div _ _
  have hh := prime_power_full_root_label_preserved hp hζ
    (fun r l => f ((r : ℕ) + q * (l : ℕ)))
    (fun r => hf r r.isLt) r l a (by
      change ∑ j, (a j : ℚ) • ζ ^ ((r j : ℕ) + q * (l j : ℕ)) = 0
      simpa only [hsplit] using hz)
  simpa only [hsplit] using hh

/-- The actual two-root spectrum has the same integer relations as any
symmetric, fibre-zero label family in an additive group with injective doubling. -/
theorem prime_power_real_label_preserved
    {p k : ℕ} (hp : Nat.Prime (p + 1)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ ((p + 1) ^ (k + 1)))
    {κ A : Type*} [Fintype κ] [AddCommGroup A]
    (hd : Function.Injective (fun x : A => (2 : ℤ) • x))
    (f : ℕ → A) (hf : ∀ r < (p + 1)^k,
      ∑ l : Fin (p + 1), f (r + (p + 1)^k * (l : ℕ)) = 0)
    (hs : ∀ i < (p + 1)^(k+1), f (reflectExponent ((p + 1)^(k+1)) i) = f i)
    (i : κ → Fin ((p + 1)^(k+1))) (a : κ → ℤ)
    (hz : ∑ j, (a j : ℚ) •
      (ζ ^ (i j : ℕ) + ζ ^ reflectExponent ((p + 1)^(k+1)) (i j)) = 0) :
    ∑ j, a j • f (i j) = 0 := by
  let n := (p + 1)^(k+1)
  let I : κ × Fin 2 → ℕ :=
    fun j => if j.2 = 0 then (i j.1 : ℕ) else reflectExponent n (i j.1)
  have hI : ∀ j, I j < n := by
    intro j
    dsimp only [I]
    split
    · exact (i j.1).isLt
    · exact reflectExponent_lt (i j.1).isLt
  have hz' : ∑ j : κ × Fin 2, (a j.1 : ℚ) • ζ ^ I j = 0 := by
    rw [Fintype.sum_prod_type]
    simpa [I, Fin.sum_univ_two, smul_add] using hz
  have hh := prime_power_natural_root_label_preserved hp hζ f hf I hI
    (fun j : κ × Fin 2 => a j.1) hz'
  rw [Fintype.sum_prod_type] at hh
  have hsym (j : κ) : f (reflectExponent n (i j)) = f (i j) := hs _ (i j).isLt
  have hh' : ∑ j, (a j • f (i j) + a j • f (i j)) = 0 := by
    simpa [I, Fin.sum_univ_two, hsym] using hh
  rw [Finset.sum_add_distrib] at hh'
  apply hd
  simpa [two_zsmul] using hh'

#print axioms reflectExponent_lt
#print axioms reflectExponent_root_mul
#print axioms prime_power_natural_root_label_preserved
#print axioms prime_power_real_label_preserved

end CyclePilotReduction

