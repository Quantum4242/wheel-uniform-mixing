import CyclePilotCosineAlgebra

/-! Correlated trivial/nontrivial character categories and exact strict
slack by subtracting the zero-coherence baseline. -/
noncomputable section
namespace CyclePilotCorrelatedCategories
open scoped BigOperators
open Finset

def marginal (M c : ℝ) : ℝ := (1+(M-1)*c)/M
def joint (E O c d : ℝ) : ℝ :=
  (1+(E-1)*c+(O-1)*c+(E-1)*(O-1)*d)/(E*O)

def mass (E O c d : ℝ) (s t : Bool) : ℝ :=
  match s,t with
  | true,true => joint E O c d
  | true,false => marginal E c - joint E O c d
  | false,true => marginal O c - joint E O c d
  | false,false => 1-marginal E c-marginal O c+joint E O c d

def factor (M : ℝ) (s : Bool) (zero : Bool) : ℝ :=
  if zero then 1 else if s then 1 else -1/(M-1)

/-- Total mass of all four categories. -/
theorem mass_sum (E O c d : ℝ) :
    ∑ s : Bool, ∑ t : Bool, mass E O c d s t = 1 := by
  simp [Fintype.sum_bool,mass]

/-- The joint law has precisely the requested first and cross means,
including the cases where one or both labels are zero. -/
theorem mass_moment (E O c d : ℝ) (hE : 1<E) (hO : 1<O)
    (zE zO : Bool) :
    ∑ s : Bool, ∑ t : Bool, mass E O c d s t * factor E s zE * factor O t zO =
      if zE then (if zO then 1 else c) else (if zO then c else d) := by
  have hEn : E≠0 := by linarith
  have hOn : O≠0 := by linarith
  have hE1 : E-1≠0 := by linarith
  have hO1 : O-1≠0 := by linarith
  cases zE <;> cases zO <;> simp [Fintype.sum_bool,mass,factor,joint,marginal] <;>
    field_simp [hEn,hOn,hE1,hO1] <;> ring

theorem baseline_pos (E O : ℝ) (hE : 1<E) (hO : 1<O) (s t : Bool) :
    0 < mass E O 0 0 s t := by
  have hEn : 0<E := by linarith
  have hOn : 0<O := by linarith
  have h : mass E O 0 0 s t =
      (if s then 1/E else (E-1)/E)*(if t then 1/O else (O-1)/O) := by
    cases s <;> cases t <;> simp [mass,joint,marginal] <;>
      field_simp [ne_of_gt hEn,ne_of_gt hOn] <;> ring
  rw [h]
  split_ifs <;> exact mul_pos (div_pos (by linarith) hEn) (div_pos (by linarith) hOn)

/-- A strictly positive category law admits explicit positive attenuation
with the same attenuated target moments. -/
theorem strict_slack (E O c d : ℝ) (hE : 1<E) (hO : 1<O)
    (hpos : ∀ s t, 0<mass E O c d s t) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧ ∃ P : Bool → Bool → ℝ,
      (∀ s t, 0≤P s t) ∧ (∑ s : Bool, ∑ t : Bool,P s t)=1 ∧
      ∀ zE zO : Bool, (1-ε)*(∑ s : Bool, ∑ t : Bool,
        P s t * factor E s zE * factor O t zO) =
          if zE then (if zO then 1-ε else c) else (if zO then c else d) := by
  let δ := min (min (mass E O c d false false) (mass E O c d false true))
    (min (mass E O c d true false) (mass E O c d true true))
  have hδ : 0<δ := lt_min (lt_min (hpos _ _) (hpos _ _)) (lt_min (hpos _ _) (hpos _ _))
  have hδle (s t : Bool) : δ≤mass E O c d s t := by
    cases s <;> cases t
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ1 : δ≤1 := by
    have hh := mass_sum E O c d
    simp only [Fintype.sum_bool] at hh
    linarith [hδle false false,hpos false true,hpos true false,hpos true true]
  let ε := δ/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε<1 := by dsimp [ε]; linarith
  let P : Bool → Bool → ℝ := fun s t => (mass E O c d s t-ε*mass E O 0 0 s t)/(1-ε)
  have hbase_le (s t : Bool) : mass E O 0 0 s t ≤ 1 := by
    have hh := mass_sum E O 0 0
    simp only [Fintype.sum_bool] at hh
    have h₁ := baseline_pos E O hE hO false false
    have h₂ := baseline_pos E O hE hO false true
    have h₃ := baseline_pos E O hE hO true false
    have h₄ := baseline_pos E O hE hO true true
    cases s <;> cases t <;> linarith
  have hP (s t : Bool) : 0≤P s t := by
    unfold P
    apply div_nonneg _ (by linarith)
    have hh := mul_le_of_le_one_right hε.le (hbase_le s t)
    have hd := hδle s t
    dsimp [ε] at hh ⊢
    linarith
  have hnorm : (∑ s : Bool,∑ t : Bool,P s t)=1 := by
    unfold P
    simp_rw [← sum_div, sum_sub_distrib, ← mul_sum]
    rw [mass_sum,mass_sum]
    simpa only [mul_one] using div_self (ne_of_gt (sub_pos.mpr hε1))
  refine ⟨ε,hε,hε1,P,hP,hnorm,?_⟩
  intro zE zO
  have hterm (s t : Bool) : (1-ε)*(P s t * factor E s zE * factor O t zO) =
      mass E O c d s t * factor E s zE * factor O t zO -
      ε*(mass E O 0 0 s t * factor E s zE * factor O t zO) := by
    unfold P
    field_simp [ne_of_gt (sub_pos.mpr hε1)]
    <;> ring
  simp_rw [mul_sum,hterm,sum_sub_distrib,← mul_sum]
  rw [mass_moment E O c d hE hO, mass_moment E O 0 0 hE hO]
  cases zE <;> cases zO <;> simp

/-- Fourfold-cycle categories with sine group size m simplify without any
asymptotic inequality; every entry is strictly positive if K<2m−1. -/
theorem fourfold_mass_pos (m K : ℝ) (hm : 2<m) (hK : 1<K) (hK' : K<2*m-1)
    (s t : Bool) : 0 < mass K m (-1/(2*m-1)) (1/((2*m-1)*(m-1))) s t := by
  have hm0 : 0<m := by linarith
  have hK0 : 0<K := by linarith
  have hD : 0<2*m-1 := by linarith
  have hm1 : 0<m-1 := by linarith
  have hformula : mass K m (-1/(2*m-1)) (1/((2*m-1)*(m-1))) s t =
      match s,t with
      | true,true => 1/((2*m-1)*K)
      | true,false => (2*m-K-1)/((2*m-1)*K)
      | false,true => (K-1)/((2*m-1)*K)
      | false,false => (K-1)/K := by
    cases s <;> cases t <;> simp [mass,joint,marginal] <;>
      field_simp [ne_of_gt hm0,ne_of_gt hK0,ne_of_gt hD,ne_of_gt hm1] <;> ring_nf <;>
      field_simp [show -1+m*2≠0 by linarith] <;> ring
  rw [hformula]
  cases s <;> cases t <;>
    exact div_pos (by linarith) (by first | exact mul_pos hD hK0 | exact hK0)

#print axioms fourfold_mass_pos
#print axioms mass_sum
#print axioms mass_moment
#print axioms baseline_pos
#print axioms strict_slack
end CyclePilotCorrelatedCategories
