import MatrixCore
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! Candidate physical bridge: prove the actual matrix-exponential tensor
identity directly by continuous ring homomorphisms; no diagonalization
or eigenvector enumeration is required. -/

noncomputable section
namespace ProductResonance
open scoped Matrix Kronecker Matrix.Norms.Operator
open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def leftLift : Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix n n ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := by rw [Matrix.add_kronecker]
  map_mul' A B := by
    simpa only [mul_one] using Matrix.mul_kronecker_mul A B (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)

def rightLift : Matrix n n ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun B := (1 : Matrix m m ℂ) ⊗ₖ B
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' A B := by rw [Matrix.kronecker_add]
  map_mul' A B := by
    simpa only [one_mul] using Matrix.mul_kronecker_mul (1 : Matrix m m ℂ) (1 : Matrix m m ℂ) A B

private theorem continuous_leftLift : Continuous (leftLift (m := m) (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun A : Matrix m m ℂ => A i.1 j.1 * (1 : Matrix n n ℂ) i.2 j.2)
  exact (continuous_id.matrix_elem i.1 j.1).mul continuous_const

private theorem continuous_rightLift : Continuous (rightLift (m := m) (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun B : Matrix n n ℂ => (1 : Matrix m m ℂ) i.1 j.1 * B i.2 j.2)
  exact continuous_const.mul (continuous_id.matrix_elem i.2 j.2)

theorem exp_kronecker_one (A : Matrix m m ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) =
      NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℂ) := by
  exact (NormedSpace.map_exp (leftLift (m := m) (n := n)) continuous_leftLift A).symm

theorem exp_one_kronecker (B : Matrix n n ℂ) :
    NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ B) =
      (1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp B := by
  exact (NormedSpace.map_exp (rightLift (m := m) (n := n)) continuous_rightLift B).symm

theorem kronecker_sum_commute (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    Commute (A ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ B) := by
  change (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) =
    ((1 : Matrix m m ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-- The genuine matrix exponential of a Cartesian sum is factored into
the two exact physical evolutions, for arbitrary complex matrices. -/
theorem exp_kronecker_sum (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  rw [Matrix.exp_add_of_commute _ _ (kronecker_sum_commute A B),
    exp_kronecker_one, exp_one_kronecker, ← Matrix.mul_kronecker_mul]
  simp

def physicalEvolution {v : Type*} [Fintype v] [DecidableEq v]
    (H : Matrix v v ℂ) (t : ℝ) : Matrix v v ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

theorem physicalEvolution_product (A : Matrix m m ℂ) (B : Matrix n n ℂ) (t : ℝ) :
    physicalEvolution (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) t =
      physicalEvolution A t ⊗ₖ physicalEvolution B t := by
  unfold physicalEvolution
  rw [smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, exp_kronecker_sum]

theorem physicalProbability_product (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (t : ℝ) (i j : m × n) :
    Complex.normSq (physicalEvolution
      (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) t i j) =
      Complex.normSq (physicalEvolution A t i.1 j.1) *
        Complex.normSq (physicalEvolution B t i.2 j.2) := by
  rw [physicalEvolution_product]
  change Complex.normSq (physicalEvolution A t i.1 j.1 *
    physicalEvolution B t i.2 j.2) = _
  exact Complex.normSq_mul _ _

end ProductResonance
#print axioms ProductResonance.exp_kronecker_sum
#print axioms ProductResonance.physicalEvolution_product
#print axioms ProductResonance.physicalProbability_product


