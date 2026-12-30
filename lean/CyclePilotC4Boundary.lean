import CyclePilotInverseReadout

noncomputable section
namespace CyclePilotC4Boundary
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotCycleSupport

private theorem lam_eq_cos (k : ZMod 4) :
    lam k = 2 * Real.cos (2 * Real.pi * k.val / 4) := by
  unfold lam
  rw [eigenvalue_cos, Complex.ofReal_re]
  norm_num
private theorem lam0 : lam (0 : ZMod 4) = 2 := by rw [lam_eq_cos]; simp
private theorem lam1 : lam (1 : ZMod 4) = 0 := by
  rw [lam_eq_cos, show (1 : ZMod 4).val = 1 by decide]
  push_cast
  rw [show 2 * Real.pi * 1 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
private theorem lam2 : lam (2 : ZMod 4) = -2 := by
  rw [lam_eq_cos, show (2 : ZMod 4).val = 2 by decide]
  push_cast
  rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.cos_pi]
  norm_num
private theorem lam3 : lam (3 : ZMod 4) = 0 := by
  rw [show (3 : ZMod 4) = -1 by decide, lam_neg, lam1]

/-- For C4 the antipodal Fourier correlation is nonnegative pointwise. -/
theorem antipodal_correlation (t : ℝ) : R (2 : ZMod 4) t = 4 * (Real.cos (2*t))^2 := by
  unfold R
  have hs : (∑ k : ZMod 4, Real.cos (t * (lam (k+2)-lam k))) =
      ∑ k : Fin 4, Real.cos (t * (lam ((ZMod.finEquiv 4) k+2)-lam ((ZMod.finEquiv 4) k))) := by
    exact Fintype.sum_equiv (ZMod.finEquiv 4).toEquiv.symm _ _ (fun k => by simp)
  rw [hs, Fin.sum_univ_four]
  change Real.cos (t * (lam ((0 : ZMod 4)+2)-lam 0)) +
      Real.cos (t * (lam ((1 : ZMod 4)+2)-lam 1)) +
      Real.cos (t * (lam ((2 : ZMod 4)+2)-lam 2)) +
      Real.cos (t * (lam ((3 : ZMod 4)+2)-lam 3)) = _
  rw [show (0 : ZMod 4)+2=2 by decide, show (1 : ZMod 4)+2=3 by decide,
      show (2 : ZMod 4)+2=0 by decide, show (3 : ZMod 4)+2=1 by decide]
  rw [lam0, lam1, lam2, lam3]
  simp only [sub_zero, mul_zero, Real.cos_zero]
  rw [show t * (-2-2) = -(4*t) by ring, Real.cos_neg,
      show t*(2-(-2))=4*t by ring, show 4*t=2*(2*t) by ring, Real.cos_two_mul]
  ring

/-- Every positively weighted time in an exact uniform C4 law lies on the
instantaneous boundary cos²(t)=1/2. Zero-weight entries are excluded explicitly. -/
theorem physical_uniform_support (S : Finset ℝ) (p : ℝ → ℝ)
    (hp : ∀ t ∈ S, 0 ≤ p t)
    (hu : ∀ x : ZMod 4,
      ∑ t ∈ S, p t * Complex.normSq (CyclePilotMatrix.evolution adj t x 0) = 1/4)
    (t : ℝ) (ht : t ∈ S) (hpt : 0 < p t) :
    (Real.cos t)^2 = 1/2 := by
  have hz := physical_to_correlation (N := 4) (by decide) S.toList p
    (fun x => by rw [sum_map_toList]; exact hu x) (2 : ZMod 4) (by decide)
  rw [sum_map_toList] at hz
  simp_rw [antipodal_correlation] at hz
  have hnon : ∀ s ∈ S, 0 ≤ p s * (4 * (Real.cos (2*s))^2) :=
    fun s hs => mul_nonneg (hp s hs) (mul_nonneg (by norm_num) (sq_nonneg _))
  have he := (sum_eq_zero_iff_of_nonneg hnon).mp hz t ht
  have hc : Real.cos (2*t) = 0 := by
    rcases mul_eq_zero.mp he with he | he
    · exact (hpt.ne' he).elim
    · nlinarith
  rw [Real.cos_two_mul] at hc
  linarith

/-- The adjacent correlation of C4. -/
theorem adjacent_correlation (t : ℝ) : R (1 : ZMod 4) t = 4 * Real.cos (2*t) := by
  unfold R
  have hs : (∑ k : ZMod 4, Real.cos (t * (lam (k+1)-lam k))) =
      ∑ k : Fin 4, Real.cos (t * (lam ((ZMod.finEquiv 4) k+1)-lam ((ZMod.finEquiv 4) k))) := by
    exact Fintype.sum_equiv (ZMod.finEquiv 4).toEquiv.symm _ _ (fun k => by simp)
  rw [hs, Fin.sum_univ_four]
  change Real.cos (t * (lam ((0 : ZMod 4)+1)-lam 0)) +
      Real.cos (t * (lam ((1 : ZMod 4)+1)-lam 1)) +
      Real.cos (t * (lam ((2 : ZMod 4)+1)-lam 2)) +
      Real.cos (t * (lam ((3 : ZMod 4)+1)-lam 3)) = _
  rw [show (0 : ZMod 4)+1=1 by decide, show (1 : ZMod 4)+1=2 by decide,
      show (2 : ZMod 4)+1=3 by decide, show (3 : ZMod 4)+1=0 by decide]
  rw [lam0, lam1, lam2, lam3]
  rw [show t * (0 - 2) = -(2*t) by ring,
      show t * (-2 - 0) = -(2*t) by ring,
      show t * (0 - (-2)) = 2*t by ring,
      show t * (2 - 0) = 2*t by ring, Real.cos_neg]
  ring

/-- Every time on the boundary is itself instantaneously uniform. -/
theorem instantaneous_uniform_iff (t : ℝ) :
    (∀ i j : ZMod 4, Complex.normSq (CyclePilotMatrix.evolution adj t i j) = 1/4) ↔
      (Real.cos t)^2 = 1/2 := by
  constructor
  · intro h
    exact physical_uniform_support {t} (fun _ => 1) (by simp)
      (by simpa using fun x => h x 0) t (by simp) zero_lt_one
  · intro h
    have hc : Real.cos (2*t) = 0 := by rw [Real.cos_two_mul, h]; norm_num
    have hz (d : ZMod 4) (hd : d ≠ 0) : R d t = 0 := by
      fin_cases d
      · contradiction
      · change R (1 : ZMod 4) t = 0
        rw [adjacent_correlation, hc, mul_zero]
      · change R (2 : ZMod 4) t = 0
        rw [antipodal_correlation, hc]; norm_num
      · change R (3 : ZMod 4) t = 0
        rw [show (3 : ZMod 4) = -1 by decide, correlation_neg, adjacent_correlation, hc, mul_zero]
    intro i j
    simpa using CyclePilotWeighted.weightedUniform (N := 4) (by decide) [t] (fun _ => 1)
      (by simp) (fun d hd => by simpa using hz d hd) i j

#print axioms adjacent_correlation
#print axioms instantaneous_uniform_iff

#print axioms antipodal_correlation
#print axioms physical_uniform_support
end CyclePilotC4Boundary
