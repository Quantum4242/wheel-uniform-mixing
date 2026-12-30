import CyclePilotMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Exact Fourier spectral readout of ordinary cycles, using only the
primitive additive character orthogonality already in Mathlib. -/
noncomputable section
namespace CyclePilotFourier
open Finset AddChar ZMod
variable {N : ℕ} [NeZero N]

abbrev χ (a : ZMod N) : ℂ := stdAddChar a

def F : Matrix (ZMod N) (ZMod N) ℂ := fun i j => χ (i * j)
def G : Matrix (ZMod N) (ZMod N) ℂ := fun i j => (N : ℂ)⁻¹ * χ (-(i * j))

theorem characterSum (t : ZMod N) : ∑ k, χ (t * k) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

theorem FG : F * G = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [F, G]
  have h (k : ZMod N) : χ (i * k) * ((N : ℂ)⁻¹ * χ (-(k * j))) =
      (N : ℂ)⁻¹ * χ ((i - j) * k) := by
    rw [mul_left_comm, ← map_add_eq_mul]
    congr 2
    ring
  simp_rw [h, ← mul_sum]
  rw [characterSum, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, sub_ne_zero.mpr hij]

theorem GF : G * F = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [F, G]
  have h (k : ZMod N) : ((N : ℂ)⁻¹ * χ (-(i * k))) * χ (k * j) =
      (N : ℂ)⁻¹ * χ ((j - i) * k) := by
    rw [mul_assoc, ← map_add_eq_mul]
    congr 2
    ring
  simp_rw [h, ← mul_sum]
  rw [characterSum, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, sub_ne_zero.mpr (Ne.symm hij)]

def basis : (Matrix (ZMod N) (ZMod N) ℂ)ˣ := ⟨F, G, FG, GF⟩

/-- Ordinary cycle graph adjacency, modulo N. For N ≥ 3 the neighbors
are distinct and do not include the vertex itself. -/
def adj : Matrix (ZMod N) (ZMod N) ℂ := fun i j =>
  if j = i + 1 ∨ j = i - 1 then 1 else 0

def eigenvalue (k : ZMod N) : ℂ := χ k + χ (-k)

omit [NeZero N] in
private theorem distinct_neighbors (hn : 3 ≤ N) (i : ZMod N) : i + 1 ≠ i - 1 := by
  intro h
  have ht : (2 : ZMod N) = 0 := by linear_combination h
  have hd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using ht)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

omit [NeZero N] in
private theorem adj_eq_sum (hn : 3 ≤ N) (i j : ZMod N) :
    adj i j = (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0) := by
  by_cases hp : j = i + 1
  · simp [adj, hp, distinct_neighbors hn i]
  · by_cases hm : j = i - 1
    · simp [adj, hm, Ne.symm (distinct_neighbors hn i)]
    · simp [adj, hp, hm]

theorem adj_mul_F (hn : 3 ≤ N) : (adj : Matrix (ZMod N) (ZMod N) ℂ) * F =
    F * Matrix.diagonal eigenvalue := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp_rw [adj_eq_sum hn, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  simp only [F, eigenvalue, add_mul, one_mul, sub_eq_add_neg, neg_one_mul,
    map_add_eq_mul, mul_add, χ]

theorem diagonalization (hn : 3 ≤ N) : (adj : Matrix (ZMod N) (ZMod N) ℂ) =
    F * Matrix.diagonal eigenvalue * G := by
  rw [← adj_mul_F hn, mul_assoc, FG, mul_one]

/-- The eigenvalue really is the usual real cycle cosine spectrum. -/
theorem eigenvalue_cos (k : ZMod N) :
    eigenvalue k = (2 * Real.cos (2 * Real.pi * k.val / N) : ℝ) := by
  have hp : χ k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / N) :=
    ZMod.toCircle_apply k
  have hm : χ (-k) = Complex.exp (2 * Real.pi * Complex.I * (-(k.val : ℂ)) / N) := by
    simpa only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.stdAddChar_coe (N := N) (-(k.val : ℤ)))
  rw [eigenvalue, hp, hm]
  push_cast
  rw [Complex.cos]
  have ha : (2 * (Real.pi : ℂ) * Complex.I * k.val / N) =
      (2 * (Real.pi : ℂ) * k.val / N) * Complex.I := by ring
  have hb : (2 * (Real.pi : ℂ) * Complex.I * -(k.val : ℂ) / N) =
      -(2 * (Real.pi : ℂ) * k.val / N) * Complex.I := by ring
  rw [ha, hb]
  ring

theorem evolution_entry (hn : 3 ≤ N) (t : ℝ) (i j : ZMod N) :
    CyclePilotMatrix.evolution adj t i j = ∑ k, (F : Matrix (ZMod N) (ZMod N) ℂ) i k *
        Complex.exp (Complex.I * (t : ℂ) * eigenvalue k) * G k j :=
  CyclePilotMatrix.evolution_entry adj basis eigenvalue (diagonalization hn) t i j

#print axioms FG
#print axioms GF
#print axioms diagonalization
#print axioms eigenvalue_cos
#print axioms evolution_entry
end CyclePilotFourier
