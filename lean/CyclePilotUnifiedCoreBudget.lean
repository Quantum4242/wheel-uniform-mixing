import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace CyclePilotUnifiedCoreBudget

def a : ℚ := 1657 / 92

def term (p : ℕ) : ℚ := 1 / ((p : ℚ) * ((p : ℚ) - a))

def denom (p : ℕ) : ℕ := p * (92 * p - 1657)

def rounded (p : ℕ) : ℕ := (1000000000 * 92 + denom p - 1) / denom p

def smallPrimes : Finset ℕ := (Finset.range 501).filter (fun p => 103 ≤ p ∧ Nat.Prime p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem finiteRounded : ∑ p ∈ smallPrimes, rounded p = 1630974 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem roundingAll : ∀ p : Fin 501, 103 ≤ p.val → term p.val ≤ (rounded p.val : ℚ)/1000000000 := by decide +kernel

theorem finiteBound : ∑ p ∈ smallPrimes, term p ≤ (1630974 : ℚ)/1000000000 := by
  calc
    _ ≤ ∑ p ∈ smallPrimes, (rounded p : ℚ)/1000000000 := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := Finset.mem_filter.mp hp
      exact roundingAll ⟨p, Finset.mem_range.mp hm.1⟩ hm.2.1
    _ = _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum, finiteRounded]
      norm_num

theorem step (x : ℚ) (hx : 500 < x) :
    1/(x*(x-a)) ≤ (1/6)*(1/(x-a-6)-1/(x-a)) := by
  have h1 : 0 < x-a-6 := by unfold a; linarith
  have h2 : 0 < x-a := by linarith
  have h3 : 0 < a := by norm_num [a]
  calc
    _ ≤ 1/((x-a-6)*(x-a)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (mul_pos h1 h2)
      apply mul_le_mul_of_nonneg_right _ h2.le
      linarith
    _ = _ := by field_simp; ring

theorem progression (x : ℚ) (hx : 500 < x) (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/((x+6*(j:ℚ))*(x+6*(j:ℚ)-a))) ≤
      (1/6)*(1/(x-a-6)-1/(x+6*(k:ℚ)-a-6)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hk : (0 : ℚ) ≤ k := by positivity
    have hh := step (x+6*(k:ℚ)) (by linarith)
    have he : x+6*((k:ℚ)+1)-a-6 = x+6*(k:ℚ)-a := by ring
    rw [he]
    linarith

theorem progressionBound (x : ℕ) (hx : 500 < x) (k : ℕ) :
    (∑ j ∈ Finset.range k, term (x+6*j)) ≤ (1/6)*(1/((x:ℚ)-a-6)) := by
  have hx' : (500:ℚ)<x := by exact_mod_cast hx
  have h := progression (x:ℚ) hx' k
  have hk : (0 : ℚ) ≤ k := by positivity
  have hden : 0 < (x:ℚ)+6*(k:ℚ)-a-6 := by unfold a; linarith
  have hd : 0 ≤ 1/((x:ℚ)+6*(k:ℚ)-a-6) := div_nonneg (by norm_num) hden.le
  simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem uniformFiniteBound (k l : ℕ) :
    (∑ p ∈ smallPrimes, term p) + (∑ j ∈ Finset.range k, term (503+6*j)) +
      (∑ j ∈ Finset.range l, term (505+6*j)) < (47:ℚ)/20000 := by
  have h1 := finiteBound
  have h2 := progressionBound 503 (by decide) k
  have h3 := progressionBound 505 (by decide) l
  norm_num [a] at h2 h3
  linarith

theorem budgetArithmetic : (34:ℚ)/15 * (691/690) * (47/20000) +
    (136/3375)*(9476/7819)*103/(102*1154) < 4/225-1/81 := by norm_num

#print axioms finiteRounded
#print axioms roundingAll
#print axioms finiteBound
#print axioms step
#print axioms progression
#print axioms progressionBound
#print axioms uniformFiniteBound
#print axioms budgetArithmetic
end CyclePilotUnifiedCoreBudget
