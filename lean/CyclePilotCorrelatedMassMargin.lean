import CyclePilotCorrelatedCategories

/-! Sharp and simple category positivity for separate parity group sizes
strictly less than one below the half-order. -/
noncomputable section
namespace CyclePilotCorrelatedCategories
open scoped BigOperators
open Finset

theorem parity_mass_margin (L E O : ℝ) (hL : 2<L)
    (hE : 1<E) (hO : 1<O) (hEL : E<L-1) (hOL : O<L-1)
    (s t : Bool) :
    0 < mass E O (-1/(L-1)) (2/((L-1)*(L-2))) s t := by
  let c : ℝ := -1/(L-1)
  let d : ℝ := 2/((L-1)*(L-2))
  have hL1 : 0<L-1 := by linarith
  have hL2 : 0<L-2 := by linarith
  have hE0 : 0<E := by linarith
  have hO0 : 0<O := by linarith
  have hpc : marginal E c=(L-E)/((L-1)*E) := by
    unfold marginal c
    field_simp [ne_of_gt hL1,ne_of_gt hE0]
    ring
  have hpo : marginal O c=(L-O)/((L-1)*O) := by
    unfold marginal c
    field_simp [ne_of_gt hL1,ne_of_gt hO0]
    ring
  have hcov : d-c^2= L/((L-1)^2*(L-2)) := by
    unfold c d
    field_simp [ne_of_gt hL1,ne_of_gt hL2]
    ring
  have hc : 0<d-c^2 := by rw [hcov]; positivity
  have hJ : joint E O c d = marginal E c*marginal O c+
        (d-c^2)*(E-1)*(O-1)/(E*O) := by
    unfold joint marginal
    field_simp [ne_of_gt hE0,ne_of_gt hO0]
    ring
  have hEpos : 0<marginal E c := by rw [hpc]; exact div_pos (by linarith) (by positivity)
  have hOpos : 0<marginal O c := by rw [hpo]; exact div_pos (by linarith) (by positivity)
  have hE1 : marginal E c<1 := by
    rw [hpc,div_lt_one (by positivity : 0<(L-1)*E)]
    nlinarith
  have hO1 : marginal O c<1 := by
    rw [hpo,div_lt_one (by positivity : 0<(L-1)*O)]
    nlinarith
  have hJpos : 0<joint E O c d := by
    rw [hJ]
    exact add_pos (mul_pos hEpos hOpos)
      (div_pos (mul_pos (mul_pos hc (by linarith)) (by linarith)) (mul_pos hE0 hO0))
  have hleft : marginal E c-joint E O c d =
      (O-1)*L*(L-1-E)/(E*O*(L-1)*(L-2)) := by
    unfold marginal joint c d
    field_simp [ne_of_gt hE0,ne_of_gt hO0,ne_of_gt hL1,ne_of_gt hL2]
    ring
  have hright : marginal O c-joint E O c d =
      (E-1)*L*(L-1-O)/(E*O*(L-1)*(L-2)) := by
    unfold marginal joint c d
    field_simp [ne_of_gt hE0,ne_of_gt hO0,ne_of_gt hL1,ne_of_gt hL2]
    ring
  change 0<mass E O c d s t
  cases s <;> cases t
  · change 0<1-marginal E c-marginal O c+joint E O c d
    rw [hJ]
    have he : 0<(1-marginal E c)*(1-marginal O c) :=
      mul_pos (sub_pos.mpr hE1) (sub_pos.mpr hO1)
    have hj : 0<(d-c^2)*(E-1)*(O-1)/(E*O) :=
      div_pos (mul_pos (mul_pos hc (by linarith)) (by linarith)) (mul_pos hE0 hO0)
    linarith
  · change 0<marginal O c-joint E O c d
    rw [hright]
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
  · change 0<marginal E c-joint E O c d
    rw [hleft]
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
  · exact hJpos

#print axioms parity_mass_margin
end CyclePilotCorrelatedCategories

