import CyclePilotRelation

/-!
# Generic label soundness from the checked signed relation core

The actual cyclotomic coordinate reduction identities are supplied as hypotheses.
This module does not assert that CRT digit construction has been formalized.
-/

open scoped BigOperators

namespace CyclePilotRelation

/-- Expand a real spectral relation into independent retained root coordinates.
The coefficients of the resulting signed coordinate array must vanish. -/
theorem spectral_relation_coordinate_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι → ℂ) (hR : LinearIndependent ℚ R)
    (eig : κ → ℂ) (σ : ι → ι) (s : ι → ℤ)
    (c : κ → ι → ℤ) (a : κ → ℤ)
    (heig : ∀ j, eig j =
      ∑ i, ((c j i + s i * c j (σ i) : ℤ) : ℚ) • R i)
    (hz : ∑ j, (a j : ℚ) • eig j = 0) :
    ∀ i, (∑ j, a j * c j i) + s i * (∑ j, a j * c j (σ i)) = 0 := by
  classical
  let D : ι → ℤ := fun i => ∑ j, a j * c j i
  have hcoef (i : ι) :
      D i + s i * D (σ i) = ∑ j, a j * (c j i + s i * c j (σ i)) := by
    simp only [D, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ac_rfl
  have hcomb : ∑ i, ((D i + s i * D (σ i) : ℤ) : ℚ) • R i = 0 := by
    calc
      ∑ i, ((D i + s i * D (σ i) : ℤ) : ℚ) • R i =
          ∑ i, ∑ j, ((a j * (c j i + s i * c j (σ i)) : ℤ) : ℚ) • R i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoef i, Int.cast_sum, Finset.sum_smul]
      _ = ∑ j, ∑ i, ((a j * (c j i + s i * c j (σ i)) : ℤ) : ℚ) • R i :=
        Finset.sum_comm
      _ = ∑ j, (a j : ℚ) • eig j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [heig j, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Int.cast_mul, smul_smul]
      _ = 0 := hz
  exact (integer_relation_iff_zero R hR (fun i => D i + s i * D (σ i))).mp hcomb

/-- With checked coordinate reductions and signed label compatibility, every
actual spectral relation is also a label relation, for any additive abelian
target group, including groups with 2-torsion. -/
theorem spectral_label_relation_preserved
    {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommGroup A]
    (R : ι → ℂ) (hR : LinearIndependent ℚ R)
    (eig : κ → ℂ) (σ : ι → ι) (s : ι → ℤ)
    (c : κ → ι → ℤ) (a : κ → ℤ)
    (f : ι → A) (g : κ → A)
    (hσ : Function.Involutive σ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, f (σ i) = s i • f i)
    (hneg : ∀ i, σ i = i → s i = -1 → f i = 0)
    (heig : ∀ j, eig j =
      ∑ i, ((c j i + s i * c j (σ i) : ℤ) : ℚ) • R i)
    (hg : ∀ j, g j = ∑ i, c j i • f i)
    (hz : ∑ j, (a j : ℚ) • eig j = 0) :
    ∑ j, a j • g j = 0 := by
  classical
  let D : ι → ℤ := fun i => ∑ j, a j * c j i
  have hD : ∀ i, D i + s i * D (σ i) = 0 :=
    spectral_relation_coordinate_zero R hR eig σ s c a heig hz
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
    _ = 0 := signed_involution_relation_sum_zero σ s D f hσ hs hf hD hneg

#print axioms spectral_relation_coordinate_zero
#print axioms spectral_label_relation_preserved

end CyclePilotRelation

