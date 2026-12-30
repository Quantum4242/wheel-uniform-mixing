import MatrixCore
import ClockCore

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Complete graph probability readout as a function of its natural cosine. -/
def completeReadout (n : ℕ) (c : ℝ) (i j : Fin n) : ℝ :=
  (if i = j then 1 - (n : ℝ) * (2*(1-c)/(n : ℝ)^2) else 0) +
    2*(1-c)/(n : ℝ)^2

theorem completeReadout_row (n : ℕ) (c : ι → ℝ) :
    RowNormalized (fun k => completeReadout n (c k)) := by
  classical
  intro k i
  unfold completeReadout
  rw [Finset.sum_add_distrib]
  simp [nsmul_eq_mul]

theorem completeReadout_moment (n : ℕ) (hn : 2 ≤ n) (L : Law ι) (c : ι → ℝ) :
    Uniform L (fun k => completeReadout n (c k)) ↔ L.avg c = 1-(n : ℝ)/2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have off (x : ℝ) : 2*(1-x)/(n : ℝ)^2 = (2/(n : ℝ)^2)*(1-x) := by ring
  have ho : L.avg (fun k => 2*(1-c k)/(n : ℝ)^2) =
      (2/(n : ℝ)^2)*(1-L.avg c) := by
    simp_rw [off]
    rw [L.avg_smul, L.avg_sub, L.avg_const]
  constructor
  · intro h
    have he := h i j
    simp only [completeReadout, if_neg hij, zero_add, Fintype.card_fin] at he
    rw [ho] at he
    field_simp [hn0] at he
    nlinarith
  · intro h i j
    by_cases hij : i=j
    · simp only [completeReadout, if_pos hij, Fintype.card_fin]
      rw [L.avg_add, L.avg_sub, L.avg_const, L.avg_smul, ho, h]
      field_simp
      ring
    · simp only [completeReadout, if_neg hij, zero_add, Fintype.card_fin]
      rw [ho, h]
      field_simp
      ring

theorem complete_graph_size_bound (n : ℕ) (hn : 2 ≤ n) (L : Law ι) (x : ι → ℝ)
    (h : Uniform L (fun k => completeReadout n (Real.cos (x k)))) : n ≤ 4 := by
  have hm := (completeReadout_moment n hn L _).mp h
  have hbound := (L.cos_mean_bounds x).1
  rw [hm] at hbound
  exact_mod_cast (show (n : ℝ) ≤ 4 by linarith)

/-- P3, with leaves 0,1 and center 2. -/
def pathReadout (c : ℝ) (i j : Fin 3) : ℝ :=
  if i = 2 then
    if j = 2 then c^2 else (1-c^2)/2
  else if j = 2 then (1-c^2)/2
  else if i=j then ((1+c)/2)^2 else ((1-c)/2)^2

theorem pathReadout_row (c : ι → ℝ) :
    RowNormalized (fun k => pathReadout (c k)) := by
  intro k i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [pathReadout] <;> ring

theorem pathReadout_center (c : ℝ) : pathReadout c 2 2 = c^2 := by simp [pathReadout]
theorem pathReadout_cos (c : ℝ) : pathReadout c 0 0 - pathReadout c 0 1 = c := by
  simp [pathReadout]; ring

theorem pathReadout_moments (L : Law ι) (c : ι → ℝ) :
    Uniform L (fun k => pathReadout (c k)) ↔
      L.avg c = 0 ∧ L.avg (fun k => (c k)^2) = 1/3 := by
  constructor
  · intro h
    have h1 := h 0 0
    have h2 := h 0 1
    have h3 := h 2 2
    have hh : L.avg c =
        L.avg (fun k => pathReadout (c k) 0 0) -
        L.avg (fun k => pathReadout (c k) 0 1) := by
      rw [← L.avg_sub]
      congr 1
      funext k
      rw [pathReadout_cos]
    constructor
    · rw [hh, h1, h2]; ring
    · simpa [pathReadout_center] using h3
  · rintro ⟨h1,h2⟩ i j
    have plusSq : L.avg (fun k => ((1+c k)/2)^2) = 1/3 := by
      have he : (fun k => ((1+c k)/2)^2) =
          fun k => (1/4:ℝ)*(1+2*c k+(c k)^2) := by funext k; ring
      rw [he, L.avg_smul, L.avg_add, L.avg_add, L.avg_const, L.avg_smul,h1,h2]
      norm_num
    have minusSq : L.avg (fun k => ((1-c k)/2)^2) = 1/3 := by
      have he : (fun k => ((1-c k)/2)^2) =
          fun k => (1/4:ℝ)*(1-2*c k+(c k)^2) := by funext k; ring
      rw [he, L.avg_smul, L.avg_add, L.avg_sub, L.avg_const, L.avg_smul,h1,h2]
      norm_num
    have cross : L.avg (fun k => (1-(c k)^2)/2) = 1/3 := by
      have he : (fun k => (1-(c k)^2)/2) =
          fun k => (1/2:ℝ)*(1-(c k)^2) := by funext k; ring
      rw [he, L.avg_smul, L.avg_sub, L.avg_const, h2]; norm_num
    fin_cases i <;> fin_cases j <;> simp [pathReadout, plusSq, minusSq, cross, h2]

/-- Algebraic necessity for the two part sizes of a complete bipartite factor.
The premises are its off-diagonal readout equations and the cosine variance bound. -/
theorem bipartite_sizes (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (m s : ℝ)
    (hs0 : 0 ≤ s) (hm1 : -1 ≤ m) (hv : m^2 ≤ s)
    (hc : s = 1 - ((a : ℝ)*(b : ℝ))/((a:ℝ)+(b:ℝ)))
    (hA : 2 ≤ a → 1-2*m+s=(a:ℝ)^2/((a:ℝ)+(b:ℝ)))
    (hB : 2 ≤ b → 1-2*m+s=(b:ℝ)^2/((a:ℝ)+(b:ℝ))) :
    (a=1 ∧ b≤3) ∨ (b=1 ∧ a≤3) ∨ (a=2 ∧ b=2) := by
  have hN : (a:ℝ)+(b:ℝ)>0 := by positivity
  by_cases ha1 : a=1
  · left
    refine ⟨ha1, ?_⟩
    by_cases hb1 : b=1
    · omega
    · have hb2 : 2 ≤ b := by omega
      have hs : s = 1/((b:ℝ)+1) := by
        rw [hc,ha1]; push_cast; field_simp; ring
      have he := hB hb2
      rw [ha1,hs] at he
      push_cast at he
      have hm : m = 1-(b:ℝ)/2 := by
        have hden : (b:ℝ)+1 ≠ 0 := by positivity
        field_simp [hden] at he
        apply (mul_right_cancel₀ hden)
        nlinarith
      rw [hm] at hm1
      have hb4 : b≤4 := by exact_mod_cast (show (b:ℝ)≤4 by linarith)
      by_contra! hh
      have hb4' : b=4 := by omega
      rw [hm,hs,hb4'] at hv
      norm_num at hv
  · by_cases hb1 : b=1
    · right; left
      refine ⟨hb1, ?_⟩
      have ha2 : 2 ≤ a := by omega
      have hs : s = 1/((a:ℝ)+1) := by
        rw [hc,hb1]; push_cast; field_simp; ring
      have he := hA ha2
      rw [hb1,hs] at he
      push_cast at he
      have hm : m = 1-(a:ℝ)/2 := by
        have hden : (a:ℝ)+1 ≠ 0 := by positivity
        field_simp [hden] at he
        apply (mul_right_cancel₀ hden)
        nlinarith
      rw [hm] at hm1
      have ha4 : a≤4 := by exact_mod_cast (show (a:ℝ)≤4 by linarith)
      by_contra! hh
      have ha4' : a=4 := by omega
      rw [hm,hs,ha4'] at hv
      norm_num at hv
    · right; right
      have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have he : (a:ℝ)^2/((a:ℝ)+(b:ℝ))=(b:ℝ)^2/((a:ℝ)+(b:ℝ)) :=
        (hA ha2).symm.trans (hB hb2)
      have hs : (a:ℝ)^2=(b:ℝ)^2 := by
        exact (div_left_inj' hN.ne').mp he
      have hab : a=b := by
        have hmul : ((a:ℝ)-(b:ℝ))*((a:ℝ)+(b:ℝ))=0 := by nlinarith
        have hsub := (mul_eq_zero.mp hmul).resolve_right hN.ne'
        exact_mod_cast (sub_eq_zero.mp hsub)
      have hsa : s = 1-(a:ℝ)/2 := by
        rw [hc, ← hab]; field_simp; ring
      rw [hsa] at hs0
      have ha_le : a≤2 := by exact_mod_cast (show (a:ℝ)≤2 by linarith)
      omega

end
end ProductResonance

#print axioms ProductResonance.completeReadout_moment
#print axioms ProductResonance.complete_graph_size_bound
#print axioms ProductResonance.pathReadout_moments
#print axioms ProductResonance.bipartite_sizes


