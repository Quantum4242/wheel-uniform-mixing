import CyclePilotWordExpectation

/-! A word observable vanishing at a legal phase can be made arbitrarily
small at an actual positive time, using the exact ε-slack expectation. -/
noncomputable section
namespace CyclePilotWordSmall
open CyclePilotCosineAlgebra CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra
  CyclePilotWordExpectation

variable {n : Type} [Fintype n]

theorem zero_phase_small (lam : n→ℝ) (z : Phase (n:=n)) (hz : legal lam z)
    (P : WordPoly (n:=n)) (hP : wordEval z P = 0) (δ : ℝ) (hd : 0<δ) :
    ∃ t, 0<t ∧ eval (raw lam P) t < δ := by
  let c := ct (raw lam P)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (|c|/δ))
  have hk1 : (1:ℝ)<k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkR : 0 < (k:ℝ) := by linarith
  let ε := 1/(k:ℝ)
  have he : 0<ε := div_pos zero_lt_one hkR
  have he1 : ε≤1 := (div_le_iff₀ hkR).mpr (by simpa using hk1.le)
  have hc : |c| < δ * (k:ℝ) := by
    have hh := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hk)
    linarith
  have hsmall : ε*c < δ := by
    rw [show ε*c = c/k by dsimp [ε]; ring]
    apply (div_lt_iff₀ hkR).mpr
    exact (le_abs_self c).trans_lt (by linarith)
  have h := word_expectation lam z hz P ε he he1
  rw [hP,mul_zero,zero_add] at h
  exact exists_small_time _ _ _ h hsmall

#print axioms zero_phase_small
end CyclePilotWordSmall
