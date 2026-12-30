import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CyclePilotAbstract
/-! Real cosine and exact finite readout adapter. No spectral claim. -/
namespace CyclePilotReal
abbrev PosFreq := {w : ℝ // 0 < w}
theorem cosineAnnihilator (S : List PosFreq) :
    ∃ T : List ℝ, T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      ∀ w ∈ S, ∀ a : ℝ,
        (T.map (fun t => Real.cos (w.val * (t + a)))).sum = 0 := by
  let shift := fun (w : PosFreq) (t : ℝ) => t + Real.pi / w.val
  let move := fun (w : PosFreq) (a : ℝ) => Real.pi / w.val + a
  let val := fun (w : PosFreq) (t a : ℝ) => Real.cos (w.val * (t + a))
  refine CyclePilotAbstract.finiteAnnihilator (R := ℝ) (fun t : ℝ => 0 < t)
    1 zero_lt_one shift move val ?_ ?_ ?_ S
  · intro w t ht
    exact add_pos ht (div_pos Real.pi_pos w.property)
  · intro v w t a
    simp only [shift, move, val, add_assoc]
  · intro w t a
    change Real.cos (w.val * (t + a)) +
      Real.cos (w.val * (t + Real.pi / w.val + a)) = 0
    rw [show w.val * (t + Real.pi / w.val + a) =
        w.val * (t + a) + Real.pi by
      rw [add_right_comm, mul_add, mul_div_cancel₀ _ (ne_of_gt w.property)]]
    rw [Real.cos_add_pi, add_neg_cancel]
private theorem sumScale {α : Type} (T : List α) (f : α → ℝ) (r : ℝ) :
    (T.map (fun t => r * f t)).sum = r * (T.map f).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
theorem realReweight {α ι : Type} (T : List α) (density : α → ℝ)
    (obs : ι → α → ℝ) (mass : ℝ) (target : ι → ℝ)
    (hpos : 0 < mass) (hd : ∀ t ∈ T, 0 ≤ density t)
    (hm : (T.map density).sum = mass)
    (ho : ∀ j, (T.map (fun t => density t * obs j t)).sum = mass * target j) :
    ∃ w : α → ℝ, (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ j, (T.map (fun t => w t * obs j t)).sum = target j := by
  have hn : mass⁻¹ * mass = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  refine ⟨fun t => mass⁻¹ * density t, ?_, ?_, ?_⟩
  · intro t ht
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (hd t ht)
  · rw [sumScale, hm, hn]
  · intro j
    simp only [mul_assoc]
    rw [sumScale, ho j, ← mul_assoc, hn, one_mul]
private theorem sumAdd {α : Type} (T : List α) (f g : α → ℝ) :
    (T.map (fun t => f t + g t)).sum = (T.map f).sum + (T.map g).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl
noncomputable def cosPoly (c : ℝ) (terms : List (ℝ × PosFreq)) (t : ℝ) :=
  c + (terms.map (fun p => p.1 * Real.cos (p.2.val * t))).sum
theorem cosinePolyReadout (T : List ℝ) (c : ℝ) (terms : List (ℝ × PosFreq))
    (hz : ∀ p ∈ terms, (T.map (fun t => Real.cos (p.2.val * t))).sum = 0) :
    (T.map (cosPoly c terms)).sum = (T.map (fun _ => c)).sum := by
  induction terms with
  | nil => rw [show cosPoly c [] = fun _ => c by funext t; simp [cosPoly]]
  | cons p terms ih =>
    have hf : cosPoly c (p :: terms) = fun t =>
        p.1 * Real.cos (p.2.val * t) + cosPoly c terms t := by
      funext t
      simp only [cosPoly, List.map_cons, List.sum_cons]
      ac_rfl
    rw [hf, sumAdd, sumScale, hz p (by simp), mul_zero, zero_add]
    exact ih (fun q hq => hz q (by simp [hq]))
theorem finiteReadout {ι : Type} (S : List PosFreq) (density : ℝ → ℝ)
    (obs : ι → ℝ → ℝ) (C : ℝ) (target : ι → ℝ)
    (dterms : List (ℝ × PosFreq)) (oterms : ι → List (ℝ × PosFreq))
    (hc : 0 < C) (hd : ∀ t, 0 < t → 0 ≤ density t)
    (hD : ∀ t, density t = cosPoly C dterms t)
    (hO : ∀ j t, density t * obs j t = cosPoly (C * target j) (oterms j) t)
    (hdf : ∀ p ∈ dterms, p.2 ∈ S) (hof : ∀ j, ∀ p ∈ oterms j, p.2 ∈ S) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
        ∀ j, (T.map (fun t => w t * obs j t)).sum = target j := by
  obtain ⟨T, hT, hp, hz⟩ := cosineAnnihilator S
  have hzero (p : ℝ × PosFreq) (hm : p.2 ∈ S) : (T.map (fun t => Real.cos (p.2.val * t))).sum = 0 := by simpa using hz p.2 hm 0
  have hlen : 0 < (T.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hT)
  have hm : (T.map density).sum = T.length * C := by
    rw [show density = cosPoly C dterms from funext hD,
      cosinePolyReadout T C dterms (fun p h => hzero p (hdf p h))]; simp
  have ho j : (T.map (fun t => density t * obs j t)).sum = (T.length * C) * target j := by
    rw [show (fun t => density t * obs j t) = cosPoly (C * target j) (oterms j) from funext (hO j),
      cosinePolyReadout T _ _ (fun p h => hzero p (hof j p h))]; simp [mul_assoc]
  obtain ⟨w, hw, hn, ht⟩ := realReweight T density obs (T.length * C) target
    (mul_pos hlen hc) (fun t h => hd t (hp t h)) hm ho
  exact ⟨T, w, hT, hp, hw, hn, ht⟩
#print axioms finiteReadout
#print axioms cosinePolyReadout
#print axioms cosineAnnihilator
#print axioms realReweight
end CyclePilotReal
