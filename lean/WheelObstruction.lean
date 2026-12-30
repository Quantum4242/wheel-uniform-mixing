import WheelSpectrum
import LocalCapacity
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open scoped Matrix BigOperators Matrix.Norms.Operator
open Finset MeasureTheory Filter
namespace WheelObstruction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two equal rows are a conserved difference under the actual
matrix exponential, regardless of the other entries. -/
theorem equal_rows_difference (A : Matrix V V ℂ) (a b : V) (hab : a≠b)
    (h : ∀ j,A a j=A b j) (t : ℝ) :
    CyclePilotMatrix.evolution A t a a - CyclePilotMatrix.evolution A t b a = 1 := by
  let P : Matrix V V ℂ := Matrix.single a a 1 - Matrix.single a b 1
  have hp : P*A=0 := by
    ext i j
    by_cases hi:i=a
    · subst i
      simp [P,sub_mul,Matrix.single_mul_apply_same,h]
    · simp [P,sub_mul,hi]
  have hs : SemiconjBy P ((Complex.I*(t:ℂ)) • A) (0:Matrix V V ℂ) := by
    change P*((Complex.I*(t:ℂ)) • A)=0*P
    rw [Matrix.mul_smul,hp,smul_zero,zero_mul]
  have he := hs.exp_right.eq
  rw [NormedSpace.exp_zero,one_mul] at he
  have hh := congrArg (fun X : Matrix V V ℂ=>X a a) he
  change (P*CyclePilotMatrix.evolution A t) a a = P a a at hh
  dsimp only [P] at hh
  rw [sub_mul,Matrix.sub_apply,Matrix.single_mul_apply_same,Matrix.single_mul_apply_same] at hh
  simpa [P,Matrix.single,hab,Ne.symm hab] using hh

/-- A sharp, pointwise lower bound on the two return/transition
probabilities of twins. It is valid before taking any observation law. -/
theorem equal_rows_capacity (A : Matrix V V ℂ) (a b : V) (hab : a≠b)
    (h : ∀ j,A a j=A b j) (t : ℝ) :
    (1:ℝ)/2 ≤ Complex.normSq (CyclePilotMatrix.evolution A t a a) +
      Complex.normSq (CyclePilotMatrix.evolution A t b a) := by
  have hh := congrArg Complex.normSq (equal_rows_difference A a b hab h t)
  let x := CyclePilotMatrix.evolution A t a a
  let y := CyclePilotMatrix.evolution A t b a
  change Complex.normSq (x-y)=Complex.normSq 1 at hh
  have hn := Complex.normSq_nonneg (x+y)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.add_re,Complex.add_im] at hh hn ⊢
  change 1/2 ≤ x.re*x.re+x.im*x.im+(y.re*y.re+y.im*y.im)
  nlinarith

/-- A common finite probability law cannot suppress this two-site
capacity. At least one of the two entries has mean probability ≥1/4. -/
theorem averaged_equal_rows {K : Type*} [Fintype K]
    (A : Matrix V V ℂ) (a b : V) (hab : a≠b) (h : ∀ j,A a j=A b j)
    (t w : K→ℝ) (hw : ∀ k,0≤w k) (hm : ∑ k,w k=1) :
    1/4 ≤ max
      (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution A (t k) a a))
      (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution A (t k) b a)) := by
  have hh : (1:ℝ)/2 ≤
      ∑ k,w k*(Complex.normSq (CyclePilotMatrix.evolution A (t k) a a) +
        Complex.normSq (CyclePilotMatrix.evolution A (t k) b a)) := by
    calc
      _ = ∑ k,w k*(1/2:ℝ) := by rw [← sum_mul,hm,one_mul]
      _ ≤ _ := sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (equal_rows_capacity A a b hab h (t k)) (hw k))
  simp_rw [mul_add,sum_add_distrib] at hh
  by_contra! hn
  have hx := lt_of_le_of_lt (le_max_left _ _) hn
  have hy := lt_of_le_of_lt (le_max_right _ _) hn
  linarith

open WheelSpectrum
abbrev a4 : WheelSpectrum.V 4 := .inr 0
abbrev b4 : WheelSpectrum.V 4 := .inr 2

theorem wheel4_equal : ∀ j : WheelSpectrum.V 4,
    (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) a4 j = H b4 j := by
  rintro (_|j)
  · simp [H,Matrix.of_apply]
  · change CyclePilotFourier.adj (0:ZMod 4) j = CyclePilotFourier.adj (2:ZMod 4) j
    have h1 : (0:ZMod 4)+1=2-1 := by decide
    have h2 : (0:ZMod 4)-1=2+1 := by decide
    simp only [CyclePilotFourier.adj,h1,h2,or_comm]

/-- W(4) (five vertices) fails even approximate common-law uniformity:
one entry is always at least 1/20 away from the uniform target. -/
theorem wheel4_gap {K : Type*} [Fintype K] (t w : K→ℝ)
    (hw : ∀ k,0≤w k) (hm : ∑ k,w k=1) :
    ∃ i j : WheelSpectrum.V 4, (1:ℝ)/20 ≤
      |(∑ k,w k * Complex.normSq (CyclePilotMatrix.evolution
        (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) (t k) i j))-1/5| := by
  have h := averaged_equal_rows H a4 b4 (by decide) wheel4_equal t w hw hm
  rcases le_total
    (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) (t k) a4 a4))
    (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) (t k) b4 a4)) with hh|hh
  · rw [max_eq_right hh] at h
    exact ⟨b4,a4,le_trans (by linarith) (le_abs_self _)⟩
  · rw [max_eq_left hh] at h
    exact ⟨a4,a4,le_trans (by linarith) (le_abs_self _)⟩

/-- Borel laws of Hermitian evolution have integrable and bounded
entry probabilities, so the same two-site obstruction holds for
arbitrary distributions. -/
theorem probability_integrable (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : V) :
    Integrable (fun t=>Complex.normSq (CyclePilotMatrix.evolution A t i j)) μ := by
  have hc : Continuous (fun t:ℝ=>CyclePilotMatrix.evolution A t) := by
    unfold CyclePilotMatrix.evolution
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  apply (integrable_const (1:ℝ)).mono' (Complex.continuous_normSq.comp
    (hc.matrix_elem i j)).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖Complex.normSq (CyclePilotMatrix.evolution A t i j)‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)]
  let U := CyclePilotMatrix.evolution A t
  have hu := LocalCapacity.evolution_unitary A hA t
  have he := LocalCapacity.mul_star_diag U j
  change Uᴴ*U=1 at hu
  rw [hu,Matrix.one_apply_eq,Complex.one_re] at he
  rw [he]
  exact single_le_sum (fun i _=>Complex.normSq_nonneg _) (mem_univ i)

theorem borel_equal_rows (A : Matrix V V ℂ) (hA : A.IsHermitian)
    (a b : V) (hab : a≠b) (h : ∀ j,A a j=A b j)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (1:ℝ)/4 ≤ max
      (∫ t,Complex.normSq (CyclePilotMatrix.evolution A t a a) ∂μ)
      (∫ t,Complex.normSq (CyclePilotMatrix.evolution A t b a) ∂μ) := by
  have hh := integral_mono (integrable_const ((1:ℝ)/2))
    ((probability_integrable A hA μ a a).add (probability_integrable A hA μ b a))
    (equal_rows_capacity A a b hab h)
  change (∫ _ : ℝ, (1:ℝ)/2 ∂μ) ≤ ∫ t, Complex.normSq (CyclePilotMatrix.evolution A t a a) + Complex.normSq (CyclePilotMatrix.evolution A t b a) ∂μ at hh
  rw [integral_add (probability_integrable A hA μ a a)
    (probability_integrable A hA μ b a)] at hh
  simp [integral_const,Measure.real] at hh
  by_contra! hn
  have hx := lt_of_le_of_lt (le_max_left _ _) hn
  have hy := lt_of_le_of_lt (le_max_right _ _) hn
  linarith

theorem wheel_hermitian {n : ℕ} [NeZero n] : (H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ).IsHermitian := by
  apply Matrix.IsHermitian.fromBlocks
  · simp
  · ext i j
    simp [Matrix.conjTranspose_apply,Matrix.of_apply]
  · ext i j
    change starRingEnd ℂ (CyclePilotFourier.adj j i)=CyclePilotFourier.adj i j
    have he : (i=j+1 ∨ i=j-1) ↔ (j=i+1 ∨ j=i-1) := by
      constructor <;> rintro (h|h)
      · right; linear_combination -h
      · left; linear_combination -h
      · right; linear_combination -h
      · left; linear_combination -h
    unfold CyclePilotFourier.adj
    rw [if_congr he rfl rfl]
    split <;> simp

theorem wheel4_borel_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ i j : WheelSpectrum.V 4, (1:ℝ)/20 ≤
      |(∫ t, Complex.normSq (CyclePilotMatrix.evolution
        (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) t i j) ∂μ)-1/5| := by
  have h := borel_equal_rows H wheel_hermitian a4 b4 (by decide) wheel4_equal μ
  rcases le_total
    (∫ t,Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) t a4 a4) ∂μ)
    (∫ t,Complex.normSq (CyclePilotMatrix.evolution
      (H : Matrix (WheelSpectrum.V 4) (WheelSpectrum.V 4) ℂ) t b4 a4) ∂μ) with hh|hh
  · rw [max_eq_right hh] at h
    exact ⟨b4,a4,le_trans (by linarith) (le_abs_self _)⟩
  · rw [max_eq_left hh] at h
    exact ⟨a4,a4,le_trans (by linarith) (le_abs_self _)⟩

#print axioms equal_rows_difference
#print axioms equal_rows_capacity
#print axioms averaged_equal_rows
#print axioms wheel4_gap
#print axioms borel_equal_rows
#print axioms wheel4_borel_gap
end WheelObstruction

