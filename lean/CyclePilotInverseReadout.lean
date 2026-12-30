import CyclePilotCycleSupport

noncomputable section
namespace CyclePilotCycleSupport
open Finset AddChar CyclePilotFourier CyclePilotCorrelation
variable {N : ℕ} [NeZero N]

private theorem inverse_complex (hn : 3 ≤ N) (d : ZMod N) (t : ℝ) :
    ∑ x : ZMod N, χ (-(x*d)) *
      ((N : ℂ)^2 * (Complex.normSq (CyclePilotMatrix.evolution adj t x 0) : ℂ)) =
      (N : ℂ) * (R d t : ℂ) := by
  calc
    _ = ∑ x : ZMod N, ∑ e : ZMod N, χ (x*(e-d)) * (R e t : ℂ) := by
      apply sum_congr rfl
      intro x hx
      rw [probabilityFourier hn, mul_sum]
      apply sum_congr rfl
      intro e he
      rw [sub_zero, ← mul_assoc, ← map_add_eq_mul]
      congr 2
      ring
    _ = ∑ e : ZMod N, ∑ x : ZMod N, χ ((e-d)*x) * (R e t : ℂ) := by
      rw [sum_comm]
      simp_rw [mul_comm (_ : ZMod N) (_ - _)]
    _ = ∑ e : ZMod N, (if e-d = 0 then (N : ℂ) else 0) * (R e t : ℂ) := by
      simp_rw [← sum_mul, characterSum]
    _ = (N : ℂ) * (R d t : ℂ) := by
      rw [sum_eq_single d]
      · simp
      · intro e he hne
        simp [sub_ne_zero.mpr hne]
      · simp

/-- The inverse discrete Fourier transform recovers the real correlation
from the actual transition probabilities. -/
theorem correlation_from_probability (hn : 3 ≤ N) (d : ZMod N) (t : ℝ) :
    R d t = (N : ℝ) * ∑ x : ZMod N, (χ (-(x*d))).re *
      Complex.normSq (CyclePilotMatrix.evolution adj t x 0) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := inverse_complex hn d t
  have hh (x : ZMod N) :
      (N : ℂ)^2 * (Complex.normSq (CyclePilotMatrix.evolution adj t x 0) : ℂ) =
      (((N : ℝ)^2 * Complex.normSq (CyclePilotMatrix.evolution adj t x 0)) : ℂ) := by
    push_cast
    rfl
  simp_rw [hh] at h
  have hr : ∑ x : ZMod N, (χ (-(x*d))).re *
      ((N : ℝ)^2 * Complex.normSq (CyclePilotMatrix.evolution adj t x 0)) =
      (N : ℝ) * R d t := by
    simpa [Complex.mul_re, pow_two] using congrArg Complex.re h
  have he : ∑ x : ZMod N, (χ (-(x*d))).re *
      ((N : ℝ)^2 * Complex.normSq (CyclePilotMatrix.evolution adj t x 0)) =
      (N : ℝ)^2 * ∑ x : ZMod N, (χ (-(x*d))).re *
        Complex.normSq (CyclePilotMatrix.evolution adj t x 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    ring
  rw [he] at hr
  apply (mul_left_cancel₀ hN)
  rw [← hr]
  ring

private theorem list_sum_swap {α β : Type*} [Fintype β] (T : List α) (f : α → β → ℝ) :
    (T.map (fun a => ∑ b, f a b)).sum = ∑ b, (T.map (fun a => f a b)).sum := by
  induction T with
  | nil => simp
  | cons a T ih => simp [ih, sum_add_distrib]

/-- Physical uniformity at every vertex implies zero nontrivial correlations. -/
theorem physical_to_correlation (hn : 3 ≤ N) (T : List ℝ) (p : ℝ → ℝ)
    (hp : ∀ x : ZMod N,
      (T.map (fun t => p t * Complex.normSq (CyclePilotMatrix.evolution adj t x 0))).sum = 1 / N)
    (d : ZMod N) (hd : d ≠ 0) :
    (T.map (fun t => p t * R d t)).sum = 0 := by
  calc
    _ = (T.map (fun t => (N : ℝ) * ∑ x : ZMod N, (χ (-(x*d))).re *
        (p t * Complex.normSq (CyclePilotMatrix.evolution adj t x 0)))).sum := by
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [correlation_from_probability hn, mul_left_comm, mul_sum]
      congr 1
      apply sum_congr rfl
      intro x hx
      ring
    _ = (N : ℝ) * ∑ x : ZMod N, (χ (-(x*d))).re *
        (T.map (fun t => p t * Complex.normSq (CyclePilotMatrix.evolution adj t x 0))).sum := by
      rw [List.sum_map_mul_left, list_sum_swap]
      simp_rw [List.sum_map_mul_left]
    _ = 0 := by
      simp_rw [hp, ← sum_mul]
      have hchar : ∑ x : ZMod N, (χ (-(x*d))).re = 0 := by
        have he : ∑ x : ZMod N, χ (-(x*d)) = 0 := by
          simp_rw [show ∀ x : ZMod N, -(x*d) = (-d)*x from fun x => by ring]
          rw [characterSum, ite_eq_right (neg_ne_zero.mpr hd)]
        simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re he
      rw [hchar, zero_mul, mul_zero]

/-- Any exact finite positive-time physical UAM law of an ordinary cycle
can be compressed to at most floor(N/2)+1 distinct original times. -/
theorem compress_physical_law (hn : 3 ≤ N) (T : List ℝ) (p : ℝ → ℝ)
    (hp : ∀ t ∈ T, 0 ≤ p t) (ht : ∀ t ∈ T, 0 < t)
    (hm : (T.map p).sum = 1)
    (hu : ∀ i j : ZMod N,
      (T.map (fun t => p t * Complex.normSq (CyclePilotMatrix.evolution adj t i j))).sum = 1 / N) :
    ∃ S : Finset ℝ, ∃ q : ℝ → ℝ,
      S.Nonempty ∧ S.card ≤ N / 2 + 1 ∧
      (∀ t ∈ S, t ∈ T ∧ 0 < t ∧ 0 < q t) ∧
      ∑ t ∈ S, q t = 1 ∧
      ∀ i j : ZMod N,
        ∑ t ∈ S, q t * Complex.normSq (CyclePilotMatrix.evolution adj t i j) = 1 / N :=
  compress_correlation_law hn T p hp ht hm (physical_to_correlation hn T p (fun i => hu i 0))

#print axioms correlation_from_probability
#print axioms physical_to_correlation
#print axioms compress_physical_law
end CyclePilotCycleSupport
