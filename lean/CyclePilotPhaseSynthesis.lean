import CyclePilotWindowConnect
import CyclePilotPolyLinear

/-! Strict positive phase-law slack gives a finite nonnegative raw
cosine polynomial with the exact target moments, by enlarging the
normalized counting box and correcting its residuals. -/
noncomputable section
namespace CyclePilotPhaseSynthesis
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotCharacterWindow
  CyclePilotWindowConnect CyclePilotWindowMass CyclePilotPolyLinear

variable {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G]

def target (g : I → G) (χ : J → AddChar G Circle) (q : J → ℝ)
    (ε : ℝ) (w : ℝ → I → ℤ) (v : ℝ) : ℝ :=
  (1-ε) * ∑ j, q j * (ch (χ j) (tag g (w v))).re

/-- Generic density synthesis: no graph structure, no independent
frequency basis, no phase-orbit density or limiting process. -/
theorem positive_phase_density (a : I → ℝ) (g : I → G) (hs : sound a g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqm : ∑ j, q j = 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Ω : Finset ℝ) (w : ℝ → I → ℤ)
    (hpos : ∀ v ∈ Ω, 0 < v) (hw : ∀ v ∈ Ω, freq a (w v) = v) :
    ∃ P : Poly, ct P = 1 ∧ (∀ t, 0 ≤ eval P t) ∧
      ∀ v ∈ Ω, moment P v = target g χ q ε w v := by
  classical
  let m := target g χ q ε w
  let L := fun v => ((wordList a (w v)).length : ℝ)
  let B := 2 * ∑ v ∈ Ω, |m v| * L v
  have hB : 0 ≤ B := by dsimp [B,L]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (B/ε)
  have hn0 : 0 < n := by
    exact_mod_cast lt_of_le_of_lt (div_nonneg hB hε.le) hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hbudget : B/(n:ℝ) ≤ ε := by
    apply (div_le_iff₀ hnR).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    linarith
  obtain ⟨rep,hr⟩ := support_rep n a
  let A := generators a
  let S := boxSupport n A
  let b := amp n A
  let O := fun v => overlap n A v
  let D := fun j => density S b (χ j) (fun v => tag g (rep v))
  let P := [(ε,0)] ++ combine (Finset.univ : Finset J) (fun j => scale ((1-ε)*q j) (D j))
  have hDct (j : J) : ct (D j) = 1 := by
    unfold D
    rw [density_ct]
    exact amp_mass n A hn0
  have hDmom (j : J) (v : ℝ) (hv : v ∈ Ω) :
      moment (D j) v = (ch (χ j) (tag g (w v))).re * O v := by
    have hh := word_density_moment a g hs S b (χ j) rep hr (w v)
    rw [hw v hv] at hh
    exact hh.trans (congrArg (fun x : ℝ => (ch (χ j) (tag g (w v))).re * x) (intersection_overlap n A v))
  have hPct : ct P = 1 := by
    unfold P
    rw [ct_append, ct_combine]
    simp_rw [ct_scale, hDct, mul_one]
    rw [← mul_sum, hqm]
    simp [ct]
  have hPbase (t : ℝ) : ε ≤ eval P t := by
    unfold P
    rw [eval_append, eval_combine]
    simp_rw [eval_scale]
    have h : 0 ≤ ∑ j, ((1-ε)*q j)*eval (D j) t := by
      apply sum_nonneg
      intro j hj
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (hq j)) (density_nonneg _ _ _ _ _)
    simp [eval] at h ⊢
    linarith
  have hPmom (v : ℝ) (hv : v ∈ Ω) : moment P v = m v * O v := by
    unfold P
    rw [moment_append, moment_combine]
    simp_rw [moment_scale, fun j => hDmom j v hv]
    have hm0 : moment [(ε,0)] v = 0 := by
      rw [moment_formula]
      simp [ne_of_gt (hpos v hv)]
    rw [hm0, zero_add]
    simp_rw [show ∀ j, ((1-ε)*q j)*((ch (χ j) (tag g (w v))).re*O v) =
      ((1-ε)*(q j*(ch (χ j) (tag g (w v))).re))*O v by intro j; ring]
    rw [← sum_mul, ← mul_sum]
    rfl
  have hres (v : ℝ) (hv : v ∈ Ω) :
      |m v-moment P v| ≤ |m v| * (L v/n) := by
    have ho := box_overlap n A (wordList a (w v)) hn0 (wordList_mem a (w v))
    rw [wordList_sum, hw v hv] at ho
    rw [hPmom v hv, show m v-m v*O v = m v*(1-O v) by ring, abs_mul,
      abs_of_nonneg ho.1]
    exact mul_le_mul_of_nonneg_left ho.2 (abs_nonneg _)
  have hmar : 2 * ∑ v ∈ Ω, |m v-moment P v| ≤ ε := by
    calc
      _ ≤ 2 * ∑ v ∈ Ω, |m v| * (L v/n) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum hres
      _ = B/n := by
        simp_rw [← mul_div_assoc]
        rw [← sum_div, mul_div_assoc]
      _ ≤ ε := hbudget
  obtain ⟨F, hFct, hnF, hFmom⟩ := corrected_density P Ω m ε hpos hPbase hmar
  exact ⟨F, hFct.trans hPct, hnF, hFmom⟩

#print axioms positive_phase_density
end CyclePilotPhaseSynthesis
