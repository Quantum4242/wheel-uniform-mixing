import CyclePilotMomentInterface

/-! Finite Gram cosine polynomial. Positivity follows from four real
squares; the actual zero-frequency moments are read out exactly. -/
noncomputable section
namespace CyclePilotFourierSquare
open Finset CyclePilotCosineAlgebra CyclePilotCorrection

def dot (a b : ℝ → ℝ) (v u : ℝ) : ℝ := a v*a u + b v*b u

def gram (S : Finset ℝ) (a b : ℝ → ℝ) : Poly :=
  S.toList.flatMap (fun v => S.toList.map (fun u => (dot a b v u, v-u)))

private theorem list_flat_sum {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun x => ((f x).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

private theorem list_fin_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  conv => rhs; rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]

theorem gram_sum (S : Finset ℝ) (a b : ℝ → ℝ) (f : Raw → ℝ) :
    ((gram S a b).map f).sum = ∑ v ∈ S, ∑ u ∈ S, f (dot a b v u, v-u) := by
  simp only [gram, list_flat_sum, List.map_map, Function.comp_def, list_fin_sum]

/-- Even Fourier-square positivity, without complex exponential algebra. -/
theorem gram_nonneg (S : Finset ℝ) (a b : ℝ → ℝ) (t : ℝ) :
    0 ≤ eval (gram S a b) t := by
  rw [eval, gram_sum]
  simp only [dot, sub_mul, Real.cos_sub]
  have h (v u : ℝ) :
      (a v*a u+b v*b u)*(Real.cos (v*t)*Real.cos (u*t)+Real.sin (v*t)*Real.sin (u*t)) =
      (a v*Real.cos (v*t))*(a u*Real.cos (u*t)) +
      (a v*Real.sin (v*t))*(a u*Real.sin (u*t)) +
      (b v*Real.cos (v*t))*(b u*Real.cos (u*t)) +
      (b v*Real.sin (v*t))*(b u*Real.sin (u*t)) := by ring
  simp_rw [h, sum_add_distrib, ← sum_mul_sum, ← pow_two]
  positivity

theorem gram_ct (S : Finset ℝ) (a b : ℝ → ℝ) :
    ct (gram S a b) = ∑ v ∈ S, ((a v)^2 + (b v)^2) := by
  rw [ct, gram_sum]
  simp only [sub_eq_zero]
  apply sum_congr rfl
  intro v hv
  rw [sum_eq_single v]
  · simp [dot, pow_two]
  · intro u hu hne
    simp [Ne.symm hne]
  · simp [hv]

/-- Exact positive/negative frequency pairing, for any real gap. -/
theorem gram_moment (S : Finset ℝ) (a b : ℝ → ℝ) (w : ℝ) :
    moment (gram S a b) w =
      ∑ v ∈ S, if v+w ∈ S then dot a b v (v+w) else 0 := by
  rw [moment_formula, gram_sum]
  simp only
  simp_rw [sum_add_distrib]
  have hs :
      (∑ v ∈ S, ∑ u ∈ S, if v-u-w=0 then dot a b v u / 2 else 0) =
      ∑ v ∈ S, ∑ u ∈ S, if v-u+w=0 then dot a b v u / 2 else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro u hu
    have he : u-v-w=0 ↔ v-u+w=0 := by constructor <;> intro h <;> linarith
    simp [he, dot, mul_comm]
  rw [hs, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have he (u : ℝ) : v-u+w=0 ↔ u=v+w := by constructor <;> intro h <;> linarith
  simp_rw [he]
  by_cases hm : v+w ∈ S
  · rw [sum_eq_single (v+w)]
    · simp [hm]
    · intro u hu hne
      simp [hne]
    · simp [hm]
  · rw [sum_eq_zero]
    · simp [hm]
    · intro u hu
      have hne : u ≠ v+w := fun h => hm (h ▸ hu)
      simp [hne]

#print axioms gram_nonneg
#print axioms gram_ct
#print axioms gram_moment
end CyclePilotFourierSquare
