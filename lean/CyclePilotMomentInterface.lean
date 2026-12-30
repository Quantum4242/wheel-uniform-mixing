import CyclePilotCorrection

/-! Linear cosine target moments suffice for all raw product CT equations;
zero and negative frequencies are handled exactly. -/
noncomputable section
namespace CyclePilotMomentInterface
open Finset CyclePilotCosineAlgebra CyclePilotCorrection

theorem moment_zero (P : Poly) : moment P 0 = ct P := by
  rw [moment_formula, ct]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  by_cases h : p.2 = 0 <;> simp [h]

theorem moment_neg (P : Poly) (w : ℝ) : moment P (-w) = moment P w := by
  rw [moment_formula, moment_formula]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  exact add_comm _ _

theorem moment_abs (P : Poly) (w : ℝ) : moment P |w| = moment P w := by
  by_cases h : 0 ≤ w
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), moment_neg]

private theorem ct_product_single (P : Poly) (q : Raw) :
    ct (product P [q]) = q.1 * moment P q.2 := by
  rw [moment_formula]
  induction P with
  | nil => simp [ct, product]
  | cons p P ih =>
    change ct (pair p q ++ product P [q]) = _
    rw [ct_append, ih]
    simp only [List.map_cons, List.sum_cons, mul_add, ct, pair, List.map_nil,
      List.sum_nil, add_zero]
    split_ifs <;> ring

private theorem ct_product_cons (P : Poly) (q : Raw) (Q : Poly) :
    ct (product P (q::Q)) = ct (product P [q]) + ct (product P Q) := by
  induction P with
  | nil => simp [ct, product]
  | cons p P ih =>
    change ct ((pair p q ++ Q.flatMap (pair p)) ++ product P (q::Q)) =
      ct (pair p q ++ product P [q]) + ct (Q.flatMap (pair p) ++ product P Q)
    simp only [ct_append, ih]
    ring

/-- The product CT is linear in the observable's raw cosine terms. -/
theorem ct_product_moments (P Q : Poly) :
    ct (product P Q) = (Q.map (fun q => q.1 * moment P q.2)).sum := by
  induction Q with
  | nil =>
    have h : product P [] = [] := List.flatMap_eq_nil_iff.mpr (by simp)
    simp [h, ct]
  | cons q Q ih =>
    rw [ct_product_cons, ct_product_single, ih]
    rfl

variable {N : ℕ} [NeZero N]

/-- The corrected finite cosine law gives exact UAM if the target moments
satisfy the linear ordinary cycle constraints. No actual times or
per-observable product expansions are premises. -/
theorem finiteUniform_corrected (hn : 3 ≤ N) (P : Poly) (Ω : Finset ℝ)
    (m : ℝ → ℝ) (ε : ℝ)
    (hct : 0 < ct P) (hp : ∀ v ∈ Ω, 0 < v)
    (hbase : ∀ t, ε ≤ eval P t)
    (hmarg : 2 * ∑ v ∈ Ω, |m v - moment P v| ≤ ε)
    (hcover : ∀ d : ZMod N, d ≠ 0 → ∀ q ∈ correlationTerms d,
      q.2 ≠ 0 → |q.2| ∈ Ω)
    (htarget : ∀ d : ZMod N, d ≠ 0 →
      ((correlationTerms d).map (fun q =>
        q.1 * (if q.2 = 0 then ct P else m |q.2|))).sum = 0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  obtain ⟨F, hF, hnonneg, hm⟩ := corrected_density P Ω m ε hp hbase hmarg
  refine finiteUniform_poly hn F (hF.symm ▸ hct) (fun t _ => hnonneg t) ?_
  intro d hd
  rw [ct_product_moments, ← htarget d hd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  by_cases hz : q.2 = 0
  · simp [hz, moment_zero, hF]
  · simp only [hz, ite_false]
    rw [← moment_abs, hm _ (hcover d hd q hq hz)]

#print axioms moment_zero
#print axioms moment_abs
#print axioms ct_product_moments
#print axioms finiteUniform_corrected
end CyclePilotMomentInterface
