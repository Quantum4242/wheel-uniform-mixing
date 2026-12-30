import CyclePilotPolyLinear
import CyclePilotFourierSquare

/-! Real simplex Gram certificate. No finite-character group or complex
orthogonality is used; only real Gram positivity and a finite indicator sum. -/
noncomputable section
namespace CyclePilotSimplex
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotFourierSquare
  CyclePilotPolyLinear

variable {F : Type*} [Fintype F] [DecidableEq F]

def cardR (F : Type*) [Fintype F] : ℝ := Fintype.card F

def indicator (x s : F) : ℝ := if x = s then 1 else 0
def centered (x s : F) : ℝ := indicator x s - 1 / cardR F

def kernel (x y : F) : ℝ :=
  (cardR F * indicator x y - 1) / (cardR F - 1)

theorem indicator_sum (x : F) : ∑ s : F, indicator x s = 1 := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [indicator]
  · intro s hs hne
    simp [indicator, Ne.symm hne]
  · simp

theorem indicator_product_sum (x y : F) :
    ∑ s : F, indicator x s * indicator y s = indicator x y := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [indicator, eq_comm]
  · intro s hs hne
    simp [indicator, Ne.symm hne]
  · simp

theorem indicator_gram (hm : 1 < Fintype.card F) (x y : F) :
    ∑ s : F, centered x s * centered y s = indicator x y - 1 / cardR F := by
  have hm0 : cardR F ≠ 0 := by
    unfold cardR
    exact_mod_cast (show Fintype.card F ≠ 0 by omega)
  calc
    _ = ∑ s : F, (indicator x s * indicator y s -
        indicator x s * (1 / cardR F) - (1 / cardR F) * indicator y s +
        (1 / cardR F)^2) := by
      apply sum_congr rfl
      intro s hs
      unfold centered
      ring
    _ = indicator x y - 1 / cardR F := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        indicator_product_sum, indicator_sum, sum_const, card_univ, nsmul_eq_mul]
      change indicator x y - 1 * (1 / cardR F) -
        (1 / cardR F) * 1 + cardR F * (1 / cardR F)^2 = _
      field_simp
      ring

theorem simplex_gram (hm : 1 < Fintype.card F) (x y : F) :
    (cardR F / (cardR F - 1)) * (∑ s : F, centered x s * centered y s) =
      kernel x y := by
  have hmR : 1 < cardR F := by
    unfold cardR
    exact_mod_cast hm
  have hm0 : cardR F ≠ 0 := ne_of_gt (lt_trans zero_lt_one hmR)
  have hm1 : cardR F - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hmR)
  rw [indicator_gram hm, kernel]
  field_simp

theorem kernel_diag (hm : 1 < Fintype.card F) (x : F) : kernel x x = 1 := by
  have hmR : 1 < cardR F := by
    unfold cardR
    exact_mod_cast hm
  simp [kernel, indicator, ne_of_gt (sub_pos.mpr hmR)]

def density (S : Finset ℝ) (b : ℝ → ℝ) (lab : ℝ → F) : Poly :=
  scale (cardR F / (cardR F - 1))
    (combine Finset.univ (fun s : F =>
      gram S (fun v => b v * centered (lab v) s) (fun _ => 0)))

theorem density_nonneg (hm : 1 < Fintype.card F) (S : Finset ℝ) (b : ℝ → ℝ)
    (lab : ℝ → F) (t : ℝ) : 0 ≤ eval (density S b lab) t := by
  have hmR : 1 < cardR F := by
    unfold cardR
    exact_mod_cast hm
  rw [density, eval_scale, eval_combine]
  apply mul_nonneg
  · positivity
  · exact sum_nonneg (fun s _ => gram_nonneg _ _ _ _)

private theorem weighted_dot (hm : 1 < Fintype.card F) (b : ℝ → ℝ) (lab : ℝ → F)
    (v u : ℝ) :
    (cardR F / (cardR F - 1)) *
        (∑ s : F, dot (fun x => b x * centered (lab x) s) (fun _ => 0) v u) =
      (b v * b u) * kernel (lab v) (lab u) := by
  calc
    _ = (b v * b u) * ((cardR F / (cardR F - 1)) *
        (∑ s : F, centered (lab v) s * centered (lab u) s)) := by
      simp only [dot, zero_mul, add_zero]
      have h (s : F) :
          (b v * centered (lab v) s) * (b u * centered (lab u) s) =
            (b v * b u) * (centered (lab v) s * centered (lab u) s) := by ring
      simp_rw [h, ← mul_sum]
      ring
    _ = _ := by rw [simplex_gram hm]

/-- Full finite real Gram kernel readout, before any group or label-gap assumptions. -/
theorem density_moment_kernel (hm : 1 < Fintype.card F) (S : Finset ℝ)
    (b : ℝ → ℝ) (lab : ℝ → F) (w : ℝ) :
    moment (density S b lab) w =
      ∑ v ∈ S, if v+w ∈ S then (b v * b (v+w)) * kernel (lab v) (lab (v+w)) else 0 := by
  rw [density, moment_scale, moment_combine]
  simp_rw [gram_moment]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro v hv
  by_cases hu : v+w ∈ S
  · simp only [hu, ite_true]
    exact weighted_dot hm b lab v (v+w)
  · simp [hu]

theorem density_ct (hm : 1 < Fintype.card F) (S : Finset ℝ) (b : ℝ → ℝ)
    (lab : ℝ → F) : ct (density S b lab) = ∑ v ∈ S, b v ^ 2 := by
  rw [← CyclePilotMomentInterface.moment_zero, density_moment_kernel hm]
  apply sum_congr rfl
  intro v hv
  simp [hv, kernel_diag hm, pow_two]

variable [AddCommGroup F]

theorem kernel_translate (x h : F) : kernel x (x+h) = kernel 0 h := by
  have he : x = x+h ↔ (0 : F) = h := by
    constructor
    · intro hh
      apply add_left_cancel (a := x)
      simpa using hh
    · intro hh
      simp [← hh]
  simp [kernel, indicator, he]

/-- Exact cosine moment for a consistent finite-label translation. -/
theorem density_moment (hm : 1 < Fintype.card F) (S : Finset ℝ) (b : ℝ → ℝ)
    (lab : ℝ → F) (w : ℝ) (h : F)
    (hshift : ∀ v ∈ S, v+w ∈ S → lab (v+w) = lab v+h) :
    moment (density S b lab) w =
      kernel 0 h * ∑ v ∈ S, if v+w ∈ S then b v*b (v+w) else 0 := by
  rw [density_moment_kernel hm, mul_sum]
  apply sum_congr rfl
  intro v hv
  by_cases hu : v+w ∈ S
  · simp [hu, hshift v hv hu, kernel_translate, mul_comm]
  · simp [hu]

theorem kernel_zero (hm : 1 < Fintype.card F) :
    kernel (0 : F) 0 = 1 := kernel_diag hm 0

theorem kernel_nonzero (h : F) (hh : h ≠ 0) :
    kernel (0 : F) h = -1 / (cardR F - 1) := by
  simp [kernel, indicator, Ne.symm hh]

#print axioms indicator_gram
#print axioms simplex_gram
#print axioms density_nonneg
#print axioms density_moment_kernel
#print axioms density_ct
#print axioms density_moment
#print axioms kernel_nonzero
end CyclePilotSimplex
