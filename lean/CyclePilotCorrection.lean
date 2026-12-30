import CyclePilotCosineAlgebra

/-! Positive cosine-density correction. The correction acts on distinct
positive actual frequencies (not arbitrary labels). -/
noncomputable section
namespace CyclePilotCorrection
open Finset CyclePilotCosineAlgebra

def moment (P : Poly) (w : ℝ) : ℝ := ct (product P [(1,w)])

def correction (Ω : Finset ℝ) (e : ℝ → ℝ) : Poly :=
  Ω.toList.map (fun v => (2*e v,v))

theorem ct_append (P Q : Poly) : ct (P ++ Q) = ct P + ct Q := by
  simp [ct]

theorem moment_append (P Q : Poly) (w : ℝ) :
    moment (P ++ Q) w = moment P w + moment Q w := by
  simp [moment, product, List.flatMap_append, ct_append]

theorem moment_formula (P : Poly) (w : ℝ) :
    moment P w = (P.map (fun p =>
      (if p.2+w = 0 then p.1/2 else 0) + (if p.2-w = 0 then p.1/2 else 0))).sum := by
  induction P with
  | nil => simp [moment, product, ct]
  | cons p P ih =>
    change ct (pair p (1,w) ++ product P [(1,w)]) = _
    rw [ct_append, ← show moment P w = ct (product P [(1,w)]) from rfl, ih]
    simp [pair, ct]

private theorem sum_toList_map {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  conv => rhs; rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]

theorem ct_correction (Ω : Finset ℝ) (e : ℝ → ℝ)
    (hpos : ∀ v ∈ Ω, 0 < v) : ct (correction Ω e) = 0 := by
  simp only [ct, correction, List.map_map, Function.comp_def, sum_toList_map]
  apply sum_eq_zero
  intro v hv
  simp [ne_of_gt (hpos v hv)]

theorem moment_correction (Ω : Finset ℝ) (e : ℝ → ℝ)
    (hpos : ∀ v ∈ Ω, 0 < v) (w : ℝ) (hw : w ∈ Ω) :
    moment (correction Ω e) w = e w := by
  rw [moment_formula, correction, List.map_map]
  simp only [Function.comp_def, sum_toList_map]
  calc
    _ = ∑ v ∈ Ω, if v = w then e v else 0 := by
      apply sum_congr rfl
      intro v hv
      have hvw : v+w ≠ 0 := ne_of_gt (add_pos (hpos v hv) (hpos w hw))
      simp only [hvw, ite_false, zero_add]
      by_cases h : v = w
      · simp [h]
      · simp [h, sub_ne_zero.mpr h]
    _ = e w := by simp [hw]

theorem eval_correction (Ω : Finset ℝ) (e : ℝ → ℝ) (t : ℝ) :
    eval (correction Ω e) t = ∑ v ∈ Ω, 2*e v*Real.cos (v*t) := by
  simp [eval, correction, Function.comp_def]

theorem correction_floor (Ω : Finset ℝ) (e : ℝ → ℝ) (t : ℝ) :
    -(2 * ∑ v ∈ Ω, |e v|) ≤ eval (correction Ω e) t := by
  rw [eval_correction, mul_sum, ← sum_neg_distrib]
  apply sum_le_sum
  intro v hv
  have hb : |2*e v*Real.cos (v*t)| ≤ 2*|e v| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (v*t))
      (by positivity : (0:ℝ) ≤ 2*|e v|)
  exact (neg_le_neg hb).trans (neg_abs_le _)

/-- Apply the exact residuals m−moment P. Uniform positive base margin
pays the sum of absolute corrections. All moments are corrected at once. -/
theorem corrected_density (P : Poly) (Ω : Finset ℝ) (m : ℝ → ℝ) (ε : ℝ)
    (hpos : ∀ v ∈ Ω, 0 < v) (hbase : ∀ t, ε ≤ eval P t)
    (hmarg : 2 * ∑ v ∈ Ω, |m v - moment P v| ≤ ε) :
    ∃ F : Poly, ct F = ct P ∧ (∀ t, 0 ≤ eval F t) ∧
      ∀ v ∈ Ω, moment F v = m v := by
  let e := fun v => m v - moment P v
  refine ⟨P ++ correction Ω e, ?_, ?_, ?_⟩
  · rw [ct_append, ct_correction Ω e hpos, add_zero]
  · intro t
    rw [eval_append]
    have hh := correction_floor Ω e t
    dsimp [e] at hh
    linarith [hbase t]
  · intro v hv
    rw [moment_append, moment_correction Ω e hpos v hv]
    dsimp [e]
    ring

#print axioms moment_formula
#print axioms moment_correction
#print axioms correction_floor
#print axioms corrected_density
end CyclePilotCorrection
