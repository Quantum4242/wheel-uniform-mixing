import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic

open scoped BigOperators Matrix Matrix.Norms.Operator
open Matrix
namespace ProductResonance
noncomputable section
variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-- Spectral functional calculus for an arbitrary complete orthogonal family.
Zero-rank projections and degenerate spectra are allowed. -/
def resolutionHom (P : k → Matrix n n ℂ) (hP : CompleteOrthogonalIdempotents P) :
    (k → ℂ) →+* Matrix n n ℂ where
  toFun f := ∑ i, f i • P i
  map_zero' := by simp
  map_one' := by simpa using hP.complete
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    change (∑ i, (f i * g i) • P i) = (∑ i, f i • P i) * (∑ j, g j • P j)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_smul, (hP.idem i).eq]
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, hP.ortho hji.symm, smul_zero, smul_zero]
    · simp

theorem continuous_resolutionHom (P : k → Matrix n n ℂ)
    (hP : CompleteOrthogonalIdempotents P) : Continuous (resolutionHom P hP) := by
  change Continuous (fun f : k → ℂ => ∑ i, f i • P i)
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

/-- The actual matrix exponential is recovered from a resolution of the
identity, with no choice of eigenvector basis or inverse matrix. -/
theorem exp_resolution (P : k → Matrix n n ℂ) (hP : CompleteOrthogonalIdempotents P)
    (f : k → ℂ) :
    NormedSpace.exp (∑ i, f i • P i) = ∑ i, Complex.exp (f i) • P i := by
  have h := (NormedSpace.map_exp (resolutionHom P hP)
    (continuous_resolutionHom P hP) f).symm
  change NormedSpace.exp (∑ i, f i • P i) =
    ∑ i, (NormedSpace.exp f) i • P i at h
  simpa only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ] using h

end
end ProductResonance
#print axioms ProductResonance.exp_resolution

