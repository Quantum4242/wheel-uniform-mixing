import CyclePilotReduction

/-!
Prime-power root-word label soundness through the concrete deletion table.
Candidate pending actual compile.
-/

open scoped BigOperators

namespace CyclePilotReduction

def rectangularCoeff {p q : ℕ}
    (r : Fin q) (l : Fin (p + 1)) (b : Fin q × Fin p) : ℤ :=
  if b.1 = r then digitCoeff l b.2 else 0

/-- Put the one-fibre reduction into the flattened retained coordinate table. -/
theorem rectangular_reduce {p q : ℕ} {A : Type*} [AddCommGroup A]
    (f : Fin q → Fin (p + 1) → A) (hf : ∀ r, ∑ l, f r l = 0)
    (r : Fin q) (l : Fin (p + 1)) :
    f r l = ∑ b : Fin q × Fin p, rectangularCoeff r l b • f b.1 b.2.succ := by
  classical
  rw [digit_reduce (f r) (hf r) l, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single r]
  · simp [rectangularCoeff]
  · intro b hb hbr
    simp [rectangularCoeff, hbr]
  · simp

/-- An independent full-root coordinate basis transfers integer relations to
any additive group whose supplied label vectors use the same expansion. -/
theorem full_root_label_preserved
    {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommGroup A]
    (R : ι → ℂ) (hR : LinearIndependent ℚ R)
    (root : κ → ℂ) (f : ι → A) (g : κ → A)
    (c : κ → ι → ℤ) (a : κ → ℤ)
    (hroot : ∀ j, root j = ∑ i, (c j i : ℚ) • R i)
    (hg : ∀ j, g j = ∑ i, c j i • f i)
    (hz : ∑ j, (a j : ℚ) • root j = 0) :
    ∑ j, a j • g j = 0 := by
  classical
  let D : ι → ℤ := fun i => ∑ j, a j * c j i
  have hD : ∀ i, D i = 0 := by
    have hh := CyclePilotRelation.spectral_relation_coordinate_zero R hR root id
      (fun _ => 0) c a (by intro j; simpa using hroot j) hz
    simpa [D] using hh
  calc
    ∑ j, a j • g j = ∑ j, ∑ i, (a j * c j i) • f i := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hg j, Finset.smul_sum]
      simp_rw [smul_smul]
    _ = ∑ i, ∑ j, (a j * c j i) • f i := Finset.sum_comm
    _ = ∑ i, D i • f i := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [D]
      rw [Finset.sum_smul]
    _ = 0 := by simp [hD]

/-- Actual local prime-power root relation implies label relation for every
fibre-zero label family, with no restriction on torsion. -/
theorem prime_power_full_root_label_preserved
    {p k : ℕ} (hp : Nat.Prime (p + 1)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ ((p + 1) ^ (k + 1)))
    {κ A : Type*} [Fintype κ] [AddCommGroup A]
    (f : Fin ((p + 1)^k) → Fin (p + 1) → A)
    (hf : ∀ r, ∑ l, f r l = 0)
    (r : κ → Fin ((p + 1)^k)) (l : κ → Fin (p + 1)) (a : κ → ℤ)
    (hz : ∑ j, (a j : ℚ) • ζ ^ ((r j : ℕ) + (p + 1)^k * (l j : ℕ)) = 0) :
    ∑ j, a j • f (r j) (l j) = 0 := by
  have hp0 : 0 < p := by
    have := hp.two_le
    omega
  have hq : 0 < (p + 1)^k := pow_pos (Nat.succ_pos _) _
  have h' : IsPrimitiveRoot ζ ((p + 1)^k * (p + 1)) := by
    simpa only [pow_succ] using hζ
  let R : Fin ((p + 1)^k) × Fin p → ℂ :=
    fun b => ζ ^ ((b.1 : ℕ) + (p + 1)^k * (b.2.succ : ℕ))
  have hR : LinearIndependent ℚ R := prime_power_retained_independent hp hζ
  let root : κ → ℂ := fun j => ζ ^ ((r j : ℕ) + (p + 1)^k * (l j : ℕ))
  let c : κ → Fin ((p + 1)^k) × Fin p → ℤ := fun j => rectangularCoeff (r j) (l j)
  have hroot : ∀ j, root j = ∑ i, (c j i : ℚ) • R i := by
    intro j
    have hF : ∀ r : Fin ((p + 1)^k),
        ∑ l : Fin (p + 1), ζ ^ ((r : ℕ) + (p + 1)^k * (l : ℕ)) = 0 := by
      intro r
      calc
        _ = ∑ l ∈ Finset.range (p + 1), ζ ^ ((r : ℕ) + (p + 1)^k * l) :=
          Fin.sum_univ_eq_sum_range (fun l : ℕ => ζ ^ ((r : ℕ) + (p + 1)^k * l)) (p + 1)
        _ = 0 := CyclePilotRelation.primitive_fiber_sum_zero
          (Nat.succ_lt_succ hp0) hq h' (r : ℕ)
    dsimp only [root, c, R]
    simp only [Int.cast_smul_eq_zsmul]
    exact rectangular_reduce
      (fun r l => ζ ^ ((r : ℕ) + (p + 1)^k * (l : ℕ))) hF (r j) (l j)
  exact full_root_label_preserved R hR root (fun b => f b.1 b.2.succ)
    (fun j => f (r j) (l j)) c a hroot
      (fun j => rectangular_reduce f hf (r j) (l j)) hz

#print axioms rectangular_reduce
#print axioms full_root_label_preserved
#print axioms prime_power_full_root_label_preserved

end CyclePilotReduction

