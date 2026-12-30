import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical matrix exponential readout and a C4 pilot. No assumed
matrix-exponential spectral theorem: reuse Mathlib's unit-conjugation
and diagonal exponential lemmas. -/
noncomputable section
namespace CyclePilotMatrix
open scoped Matrix

def evolution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • A)

/-- Read out the *actual* matrix exponential from a supplied diagonalization. -/
theorem evolution_diagonalized {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (U : (Matrix n n ℂ)ˣ) (lam : n → ℂ)
    (hA : A = (U : Matrix n n ℂ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix n n ℂ))
    (t : ℝ) :
    evolution A t =
      (U : Matrix n n ℂ) *
        Matrix.diagonal (fun k => Complex.exp (Complex.I * (t : ℂ) * lam k)) *
        (↑U⁻¹ : Matrix n n ℂ) := by
  rw [evolution, hA, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.diagonal_smul, Matrix.exp_units_conj, Matrix.exp_diagonal]
  simp only [Pi.exp_def, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]

/-- Entrywise physical readout; the input diagonalization is the only
spectral premise. This is the finite scalar spectral sum used downstream. -/
theorem evolution_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (U : (Matrix n n ℂ)ˣ) (lam : n → ℂ)
    (hA : A = (U : Matrix n n ℂ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix n n ℂ))
    (t : ℝ) (i j : n) :
    evolution A t i j =
      ∑ k, (U : Matrix n n ℂ) i k *
        Complex.exp (Complex.I * (t : ℂ) * lam k) * (↑U⁻¹ : Matrix n n ℂ) k j := by
  rw [evolution_diagonalized A U lam hA t, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]

/-- Ordinary unsigned C4 adjacency, indexed modulo four. -/
def cycle4Adj : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  if j = i + 1 ∨ i = j + 1 then 1 else 0

def eigenBasis4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, -1, 1; 1, -1, 1, -1]

def inverseBasis4 : Matrix (Fin 4) (Fin 4) ℂ := (1 / 4 : ℂ) • eigenBasis4

private theorem leftInv4 : eigenBasis4 * inverseBasis4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis4, inverseBasis4, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem rightInv4 : inverseBasis4 * eigenBasis4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis4, inverseBasis4, Matrix.mul_apply, Fin.sum_univ_succ]

def basis4 : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
  ⟨eigenBasis4, inverseBasis4, leftInv4, rightInv4⟩

def eigenvalue4 : Fin 4 → ℂ := ![2, 0, 0, -2]

theorem spectrum4 : cycle4Adj =
    (basis4 : Matrix (Fin 4) (Fin 4) ℂ) * Matrix.diagonal eigenvalue4 *
      (↑basis4⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  change cycle4Adj i j =
    (eigenBasis4 * Matrix.diagonal eigenvalue4 * inverseBasis4) i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [cycle4Adj, eigenBasis4, inverseBasis4, eigenvalue4, Fin.sum_univ_succ]

private theorem phases4 : (fun k => Complex.exp
    (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * eigenvalue4 k)) =
      ![Complex.I, 1, 1, -Complex.I] := by
  funext k
  fin_cases k
  · change Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 2) = Complex.I
    push_cast
    rw [show Complex.I * ((Real.pi : ℂ) / 4) * 2 =
      (Real.pi : ℂ) / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  · simp [eigenvalue4]
  · simp [eigenvalue4]
  · change Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (-2)) = -Complex.I
    push_cast
    rw [show Complex.I * ((Real.pi : ℂ) / 4) * (-2) =
      -(Real.pi : ℂ) / 2 * Complex.I by ring]
    exact Complex.exp_neg_pi_div_two_mul_I

def quarterEvolution4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, Complex.I/2, -1/2, Complex.I/2;
    Complex.I/2, 1/2, Complex.I/2, -1/2;
    -1/2, Complex.I/2, 1/2, Complex.I/2;
    Complex.I/2, -1/2, Complex.I/2, 1/2]

theorem evolution4_quarter : evolution cycle4Adj (Real.pi / 4) = quarterEvolution4 := by
  rw [evolution_diagonalized _ basis4 eigenvalue4 spectrum4, phases4]
  ext i j
  change (eigenBasis4 * Matrix.diagonal ![Complex.I, 1, 1, -Complex.I] * inverseBasis4) i j =
    quarterEvolution4 i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenBasis4, inverseBasis4, quarterEvolution4, Fin.sum_univ_succ] <;> ring

theorem uniform4_quarter (i j : Fin 4) :
    ‖evolution cycle4Adj (Real.pi / 4) i j‖ ^ 2 = (1 / 4 : ℝ) := by
  rw [evolution4_quarter, Complex.sq_norm]
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterEvolution4, Complex.normSq_apply, Complex.div_re, Complex.div_im]

theorem cycle4_finiteLaw :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : Fin 4, (T.map (fun t => w t * ‖evolution cycle4Adj t i j‖ ^ 2)).sum =
        (1 / 4 : ℝ) := by
  refine ⟨[Real.pi / 4], fun _ => 1, by simp, ?_, by simp, by simp, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    rw [ht]
    exact div_pos Real.pi_pos (by norm_num)
  · intro i j
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul, uniform4_quarter]

#print axioms evolution_diagonalized
#print axioms evolution_entry
#print axioms spectrum4
#print axioms uniform4_quarter
#print axioms cycle4_finiteLaw
end CyclePilotMatrix
