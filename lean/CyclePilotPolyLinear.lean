import CyclePilotCorrection

/-! Linear operations on the existing finite cosine polynomial representation. -/
noncomputable section
namespace CyclePilotPolyLinear
open Finset CyclePilotCosineAlgebra CyclePilotCorrection

def scale (c : ℝ) (P : Poly) : Poly := P.map (fun p => (c * p.1, p.2))

def combine {J : Type*} (S : Finset J) (P : J → Poly) : Poly := S.toList.flatMap P

theorem eval_scale (c : ℝ) (P : Poly) (t : ℝ) :
    eval (scale c P) t = c * eval P t := by
  induction P with
  | nil => simp [scale, eval]
  | cons p P ih =>
    simp only [scale, List.map_cons, eval, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem ct_scale (c : ℝ) (P : Poly) :
    ct (scale c P) = c * ct P := by
  induction P with
  | nil => simp [scale, ct]
  | cons p P ih =>
    simp only [scale, List.map_cons, ct, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : p.2 = 0 <;> simp [h, mul_add]

theorem moment_scale (c : ℝ) (P : Poly) (w : ℝ) :
    moment (scale c P) w = c * moment P w := by
  induction P with
  | nil => simp [scale, moment_formula]
  | cons p P ih =>
    simp only [moment_formula, scale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h1 : p.2+w = 0 <;> by_cases h2 : p.2-w = 0 <;> simp [h1, h2] <;> ring

private theorem list_flat_sum {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun x => ((f x).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

private theorem list_fin_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  conv => rhs; rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]

theorem eval_combine {J : Type*} (S : Finset J) (P : J → Poly) (t : ℝ) :
    eval (combine S P) t = ∑ j ∈ S, eval (P j) t := by
  simp only [combine, eval, list_flat_sum, list_fin_sum]

theorem ct_combine {J : Type*} (S : Finset J) (P : J → Poly) :
    ct (combine S P) = ∑ j ∈ S, ct (P j) := by
  simp only [combine, ct, list_flat_sum, list_fin_sum]

theorem moment_combine {J : Type*} (S : Finset J) (P : J → Poly) (w : ℝ) :
    moment (combine S P) w = ∑ j ∈ S, moment (P j) w := by
  simp only [combine, moment_formula, list_flat_sum, list_fin_sum]

#print axioms eval_scale
#print axioms ct_scale
#print axioms moment_scale
#print axioms eval_combine
#print axioms ct_combine
#print axioms moment_combine
end CyclePilotPolyLinear
