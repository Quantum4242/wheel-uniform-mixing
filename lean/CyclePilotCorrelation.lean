import CyclePilotFourier
import CyclePilotReal

/-! Exact difference-frequency correlation bridge for ordinary cycles.
Exact reflection and Fourier correlation of the physical exponential. -/
noncomputable section
namespace CyclePilotCorrelation
open Finset AddChar CyclePilotFourier
variable {N : ℕ} [NeZero N]

def lam (k : ZMod N) : ℝ := (eigenvalue k).re
theorem eigenvalue_real (k : ZMod N) : eigenvalue k = (lam k : ℂ) := by
  unfold lam
  rw [eigenvalue_cos, Complex.ofReal_re]
theorem lam_neg (k : ZMod N) : lam (-k) = lam k := by
  simp [lam, eigenvalue, add_comm]

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring
private theorem phase_conj (x : ℝ) : starRingEnd ℂ (phase x) = phase (-x) := by
  rw [phase, ← Complex.exp_conj, phase, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring
private theorem phase_re (x : ℝ) : (phase x).re = Real.cos x :=
  Complex.exp_ofReal_mul_I_re x
private theorem char_conj (k : ZMod N) : starRingEnd ℂ (χ k) = χ (-k) := by
  change starRingEnd ℂ (ZMod.stdAddChar k) = ZMod.stdAddChar (-k)
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

def R (d : ZMod N) (t : ℝ) : ℝ := ∑ k, Real.cos (t * (lam (k + d) - lam k))
def RC (d : ZMod N) (t : ℝ) : ℂ := ∑ k, phase (t * (lam (k + d) - lam k))

theorem RC_conj (d : ZMod N) (t : ℝ) : starRingEnd ℂ (RC d t) = RC d t := by
  unfold RC
  rw [map_sum]
  refine Fintype.sum_equiv ((Equiv.addRight d).trans (Equiv.neg _)) _ _ fun k => ?_
  change starRingEnd ℂ (phase (t * (lam (k+d) - lam k))) = phase (t*(lam (-(k+d)+d)-lam (-(k+d))))
  rw [phase_conj]
  rw [show -(k + d) + d = -k by ring, lam_neg, lam_neg]
  congr 1
  ring

theorem RC_real (d : ZMod N) (t : ℝ) : RC d t = (R d t : ℂ) := by
  rw [← Complex.conj_eq_iff_re.mp (RC_conj d t)]
  simp only [RC, R, Complex.re_sum, phase_re]

theorem R_zero (t : ℝ) : R (0 : ZMod N) t = (N : ℝ) := by
  simp [R, ZMod.card]

private def S (x : ZMod N) (t : ℝ) : ℂ := ∑ k, phase (t * lam k) * χ (x * k)

theorem amplitude (hn : 3 ≤ N) (t : ℝ) (i j : ZMod N) :
    CyclePilotMatrix.evolution adj t i j = (N : ℂ)⁻¹ * S (i-j) t := by
  rw [CyclePilotFourier.evolution_entry hn, S, mul_sum]
  apply sum_congr rfl
  intro k hk
  simp only [F, G, eigenvalue_real, phase]
  rw [show Complex.I * (t : ℂ) * (lam k : ℂ) = (↑(t * lam k) : ℂ) * Complex.I by push_cast; ring]
  rw [show χ ((i - j) * k) = χ (i * k) * χ (-(k * j)) by
    rw [← map_add_eq_mul]; congr 1; ring]
  ring

private theorem product_sum (x : ZMod N) (t : ℝ) :
    S x t * starRingEnd ℂ (S x t) = ∑ d, χ (x*d) * RC d t := by
  unfold S
  rw [map_sum, sum_mul]
  simp_rw [mul_sum, map_mul, phase_conj, char_conj]
  rw [sum_comm]
  have hl (k : ZMod N) :
      (∑ l : ZMod N, (phase (t * lam l) * χ (x*l)) *
        (phase (-(t * lam k)) * χ (-(x*k)))) =
      ∑ d : ZMod N, χ (x*d) * phase (t * (lam (k+d) - lam k)) := by
    refine Fintype.sum_equiv (Equiv.addRight k).symm _ _ fun l => ?_
    have he : (Equiv.addRight k).symm l = l-k := by simp [sub_eq_add_neg]
    rw [he]
    rw [show k + (l-k) = l by ring, show x*(l-k) = x*l + -(x*k) by ring,
      show χ (x*l + -(x*k)) = χ (x*l) * χ (-(x*k)) from ZMod.stdAddChar.map_add_eq_mul _ _,
      show t * (lam l - lam k) = t*lam l + -(t*lam k) by ring, phase_add]
    ring
  simp_rw [hl]
  rw [sum_comm]
  simp only [RC, mul_sum]

/-- Exact norm-square Fourier formula from the real adjacency matrix exponential. -/
theorem probabilityFourier (hn : 3 ≤ N) (t : ℝ) (i j : ZMod N) :
    (N : ℂ)^2 * (Complex.normSq (CyclePilotMatrix.evolution adj t i j) : ℂ) =
      ∑ d, χ ((i-j)*d) * (R d t : ℂ) := by
  rw [amplitude hn, ← Complex.mul_conj, map_mul]
  have hInv : starRingEnd ℂ ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
  rw [hInv]
  have hn0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  calc
    _ = S (i-j) t * starRingEnd ℂ (S (i-j) t) := by field_simp
    _ = _ := by rw [product_sum]; simp_rw [RC_real]

#print axioms RC_real
#print axioms amplitude
#print axioms probabilityFourier
end CyclePilotCorrelation
