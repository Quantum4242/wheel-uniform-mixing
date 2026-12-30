import CyclePilotCorrelation

noncomputable section
namespace CyclePilotWeighted
open Finset AddChar CyclePilotFourier CyclePilotCorrelation
variable {N : ℕ} [NeZero N]
/-- The real norm-square readout, with no complex moment constraints left. -/
theorem probabilityFourierReal (hn : 3 ≤ N) (t : ℝ) (i j : ZMod N) :
    (N : ℝ)^2 * Complex.normSq (CyclePilotMatrix.evolution adj t i j) =
      ∑ d, (χ ((i-j)*d)).re * R d t := by
  have h := probabilityFourier hn t i j
  have he : (N : ℂ)^2 * (Complex.normSq (CyclePilotMatrix.evolution adj t i j) : ℂ) =
      ↑((N : ℝ)^2 * Complex.normSq (CyclePilotMatrix.evolution adj t i j)) := by push_cast; rfl
  rw [he] at h
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    using congrArg Complex.re h

private theorem list_sum_swap {α β : Type*} [Fintype β] (T : List α) (f : α → β → ℝ) :
    (T.map (fun a => ∑ b, f a b)).sum = ∑ b, (T.map (fun a => f a b)).sum := by
  induction T with
  | nil => simp
  | cons a T ih => simp [ih, sum_add_distrib]

/-- Vanishing of the weighted nontrivial difference moments is sufficient
for exact physical uniform average mixing at the same common times. -/
theorem weightedUniform (hn : 3 ≤ N) (T : List ℝ) (w : ℝ → ℝ)
    (hm : (T.map w).sum = 1)
    (hz : ∀ d : ZMod N, d ≠ 0 → (T.map (fun t => w t * R d t)).sum = 0)
    (i j : ZMod N) :
    (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution adj t i j))).sum = 1 / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h :
      (N : ℝ)^2 * (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution adj t i j))).sum =
        (N : ℝ) := by
    calc
      _ = (T.map (fun t => w t * ((N : ℝ)^2 * Complex.normSq (CyclePilotMatrix.evolution adj t i j)))).sum := by
        rw [← List.sum_map_mul_left]
        congr 1
        exact List.map_congr_left (fun t _ => by ring)
      _ = (T.map (fun t => ∑ d, (χ ((i-j)*d)).re * (w t * R d t))).sum := by
        congr 1
        apply List.map_congr_left
        intro t ht
        rw [probabilityFourierReal hn, mul_sum]
        apply sum_congr rfl
        intro d hd
        ring
      _ = ∑ d, (T.map (fun t => (χ ((i-j)*d)).re * (w t * R d t))).sum := list_sum_swap _ _
      _ = (N : ℝ) := by
        simp_rw [List.sum_map_mul_left]
        rw [sum_eq_single 0]
        · simp only [mul_zero, map_zero_eq_one, Complex.one_re, one_mul, R_zero]
          have he : (T.map (fun t => w t * (N : ℝ))).sum = (N : ℝ) * (T.map w).sum := by
            rw [List.sum_map_mul_right, mul_comm]
          rw [he, hm, mul_one]
        · intro d hd hne
          rw [hz d hne, mul_zero]
        · simp
  apply (mul_left_cancel₀ (pow_ne_zero 2 hN))
  rw [h]
  field_simp

/-- The previously checked finite real-time readout turns a common density
with zero nontrivial correlation constant terms into a physical law. -/
theorem finiteUniform (hn : 3 ≤ N)
    (Sfreq : List CyclePilotReal.PosFreq) (density : ℝ → ℝ) (C : ℝ)
    (dterms : List (ℝ × CyclePilotReal.PosFreq))
    (oterms : {d : ZMod N // d ≠ 0} → List (ℝ × CyclePilotReal.PosFreq))
    (hc : 0 < C) (hd : ∀ t, 0 < t → 0 ≤ density t)
    (hD : ∀ t, density t = CyclePilotReal.cosPoly C dterms t)
    (hO : ∀ d t, density t * R d.val t = CyclePilotReal.cosPoly 0 (oterms d) t)
    (hdf : ∀ p ∈ dterms, p.2 ∈ Sfreq)
    (hof : ∀ d, ∀ p ∈ oterms d, p.2 ∈ Sfreq) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
       ∀ i j : ZMod N,
         (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution adj t i j))).sum = 1 / N := by
  obtain ⟨T, w, hT, ht, hw, hm, hz⟩ :=
    CyclePilotReal.finiteReadout Sfreq density (fun d : {d : ZMod N // d ≠ 0} => R d.val)
      C (fun _ => 0) dterms oterms hc hd hD (by simpa using hO) hdf hof
  exact ⟨T, w, hT, ht, hw, hm,
    weightedUniform hn T w hm (fun d hne => hz ⟨d, hne⟩)⟩

#print axioms probabilityFourierReal
#print axioms weightedUniform
#print axioms finiteUniform
end CyclePilotWeighted
