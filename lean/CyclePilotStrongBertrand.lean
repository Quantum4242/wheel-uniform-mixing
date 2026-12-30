/-
# Strengthened Bertrand interval for cycle constructions
The central-binomial argument adapts Mathlib.NumberTheory.Bertrand
(Patrick Stevens, Bolton Bailey; copyright 2020 Patrick Stevens;
Apache-2.0), in particular its prime-factor split, real main inequality
and finite descending prime chain. The new estimate allows one exceptional
prime near 2n, and then proves a stricter interval.
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

open scoped Finset
open Real in
private theorem real_strong_bertrand {x : ℝ} (hx : 1024 ≤ x) :
    2 * x * x * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have ys : 32 ≤ √x := by
    rw [← show √(1024 : ℝ) = 32 from (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    exact sqrt_le_sqrt hx
  have s2 : √(2 * x) ≤ (3 / 2) * √x := by
    rw [sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_right (by have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2); nlinarith [sqrt_nonneg (2:ℝ)] : √(2 : ℝ) ≤ 3 / 2) (sqrt_nonneg _)
  have s4 : 2 ≤ x ^ (1 / 4 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num,
      rpow_mul xp.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
    rw [← show √(4 : ℝ) = 2 from (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    exact sqrt_le_sqrt (by linarith)
  have b : 2 * x ≤ x ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, rpow_add xp, rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right s4 xp.le]
  have e : (2 * x) ^ √(2 * x) ≤ x ^ ((15 / 8) * √x) := calc
    _ ≤ (x ^ (5 / 4 : ℝ)) ^ √(2*x) :=
      rpow_le_rpow (by positivity) b (sqrt_nonneg _)
    _ = x ^ ((5 / 4) * √(2*x)) := (rpow_mul xp.le _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le x1 (by linarith)
  have e8 : (8 : ℝ) ≤ x ^ (√x / 8) := by
    have h := rpow_le_rpow_of_exponent_le x1 (show 1 ≤ √x / 8 by linarith)
    rw [rpow_one] at h
    exact (show 8 ≤ x by linarith).trans h
  have hpow : 8 * (2 * x) ^ √(2 * x) ≤ x ^ (2 * √x) := calc
    _ ≤ x ^ (√x / 8) * x ^ ((15/8) * √x) := mul_le_mul e8 e (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add xp]; congr 1; ring
  have base := Bertrand.real_main_inequality (show (512 : ℝ) ≤ x / 2 by linarith)
  have sq := mul_le_mul base base (by positivity) (by positivity)
  have he : (x / 2 * (2 * (x / 2)) ^ √(2 * (x / 2)) * 4 ^ (2 * (x / 2) / 3)) *
      (x / 2 * (2 * (x / 2)) ^ √(2 * (x / 2)) * 4 ^ (2 * (x / 2) / 3)) =
      (x * x / 4) * x ^ (2 * √x) * 4 ^ (2*x / 3) := by
    have hh : 2 * (x / 2) = x := by ring
    simp only [hh]
    rw [show (x / 2 * x ^ √x * 4 ^ (x / 3)) *
       (x / 2 * x ^ √x * 4 ^ (x / 3)) =
       (x*x/4) * (x ^ √x * x ^ √x) * (4 ^ (x / 3) * 4 ^ (x / 3)) by ring,
       ← rpow_add xp, ← rpow_add (by norm_num : (0:ℝ) < 4)]
    congr 2 <;> ring
  rw [he, ← rpow_add (by norm_num : (0:ℝ) < 4), show x/2+x/2=x by ring] at sq
  calc
    _ = (x*x/4) * (8 * (2*x)^√(2*x)) * 4^(2*x/3) := by ring
    _ ≤ (x*x/4) * x^(2*√x) * 4^(2*x/3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ ≤ _ := sq

namespace CyclePilotStrongBertrand
open Nat

private theorem nat_main_inequality {n : ℕ} (hn : 1024 ≤ n) :
    2 * n * n * (2*n)^sqrt (2*n) * 4^(2*n/3) ≤ 4^n := by
  rw [← @cast_le ℝ]
  simp only [cast_mul, cast_pow, ← Real.rpow_natCast, cast_ofNat]
  refine _root_.trans ?_ (real_strong_bertrand (mod_cast hn))
  gcongr
  · have h : 0 < 2 * n := by omega
    exact mod_cast h
  · exact mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact cast_div_le.trans (by norm_cast)

private theorem upper (n : ℕ) (hn : 4 ≤ n)
    (no_prime : ∀ p : ℕ, p.Prime → n < p → p ≤ 2*n → p = 2*n-1) :
    centralBinom n ≤ (2*n) * ((2*n)^sqrt (2*n) * 4^(2*n/3)) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2*n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have fact : centralBinom n =
      ∏ p ∈ insert (2*n-1) (Finset.range (2*n/3+1)), f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
      omega
    intro x hx hnot
    simp only [Finset.mem_insert, Finset.mem_range, not_or, not_lt] at hnot
    rw [Finset.mem_range] at hx
    by_cases hp : x.Prime
    · have hxn : x ≤ n := by
        by_contra! h
        exact hnot.1 (no_prime x hp h (by omega))
      simp only [f, factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega : 2 < n)
        hxn (by omega : 2*n < 3*x), pow_zero]
    · simp [f, factorization_eq_zero_of_not_prime n.centralBinom hp]
  rw [fact, Finset.prod_insert (by simp; omega)]
  let S := {p ∈ Finset.range (2*n/3+1) | Nat.Prime p}
  have eqS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2*n/3+1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← eqS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n))]
  apply mul_le_mul'
  · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
  apply mul_le_mul'
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : #(Finset.Icc 1 (sqrt (2*n))) = sqrt (2*n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

private theorem eventual (n : ℕ) (hn : 1024 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n-1 := by
  have h := Nat.four_pow_lt_mul_centralBinom n (by omega)
  contrapose! h
  have hu : centralBinom n ≤ (2*n)*((2*n)^sqrt (2*n)*4^(2*n/3)) := by
    apply upper n (by omega)
    intro p hp hnp hp2
    have hh := h p hp hnp
    have ho : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
    omega
  calc
    n * n.centralBinom ≤ n * ((2*n)*((2*n)^sqrt (2*n)*4^(2*n/3))) :=
      Nat.mul_le_mul_left _ hu
    _ = 2*n*n*(2*n)^sqrt (2*n)*4^(2*n/3) := by ring
    _ ≤ 4^n := nat_main_inequality hn

private theorem cover {n : ℕ} (q) {p : ℕ} (prime_p : p.Prime)
    (covering : p < 2*q-1)
    (h : n < q → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n-1)
    (hn : n < p) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n-1 := by
  by_cases hnq : n < q
  · exact h hnq
  · clear h
    exact ⟨p, prime_p, hn, by omega⟩

/-- A strengthened Bertrand interval, valid already for n ≥ 4. -/
theorem prime_interval (n : ℕ) (hn : 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n-1 := by
  rcases lt_or_ge n 1024 with h | h
  · replace h : n < 1031 := by omega
    revert h
    open Lean Elab Tactic in
    run_tac do
      for i in [521,263,137,71,37,23,13,11,7,5,4] do
        let i : Term := quote i
        evalTactic <| ←
          `(tactic| refine cover $i (by norm_num1) (by norm_num1) ?_)
    omega
  · exact eventual n h

/-- For prime q ≥ 7, there is a prime strictly between (q+1)/2 and q. -/
theorem for_prime (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) :
    ∃ m : ℕ, m.Prime ∧ (q+1)/2 < m ∧ m < q := by
  have ho : q % 2 = 1 := hq.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
  obtain ⟨m, hm, hlo, hhi⟩ := prime_interval ((q+1)/2) (by omega)
  exact ⟨m, hm, hlo, by omega⟩

end CyclePilotStrongBertrand

#print axioms CyclePilotStrongBertrand.prime_interval
#print axioms CyclePilotStrongBertrand.for_prime


/-! The same central-binomial exceptional-prime estimate with the one
exception moved to n+2. This proves the signed-label prime interval
without any additional analytic prime distribution theorem. -/
namespace CyclePilotStrongBertrand
open Nat

private theorem upper_shift (n : ℕ) (hn : 4 ≤ n)
    (no_prime : ∀ p : ℕ, p.Prime → n < p → p ≤ 2*n → p = n+2) :
    centralBinom n ≤ (2*n) * ((2*n)^sqrt (2*n) * 4^(2*n/3)) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2*n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have fact : centralBinom n =
      ∏ p ∈ insert (n+2) (Finset.range (2*n/3+1)), f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_range] at hx ⊢
      omega
    intro x hx hnot
    simp only [Finset.mem_insert, Finset.mem_range, not_or, not_lt] at hnot
    rw [Finset.mem_range] at hx
    by_cases hp : x.Prime
    · have hxn : x ≤ n := by
        by_contra! h
        exact hnot.1 (no_prime x hp h (by omega))
      simp only [f, factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega : 2 < n)
        hxn (by omega : 2*n < 3*x), pow_zero]
    · simp [f, factorization_eq_zero_of_not_prime n.centralBinom hp]
  rw [fact, Finset.prod_insert (by simp; omega)]
  let S := {p ∈ Finset.range (2*n/3+1) | Nat.Prime p}
  have eqS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2*n/3+1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← eqS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2*n))]
  apply mul_le_mul'
  · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
  apply mul_le_mul'
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : #(Finset.Icc 1 (sqrt (2*n))) = sqrt (2*n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le


private theorem eventual_shift (n : ℕ) (hn : 1024 ≤ n) (hnodd : n%2=1) :
    ∃ p : ℕ, p.Prime ∧ n+2 < p ∧ p < 2*n := by
  have h := Nat.four_pow_lt_mul_centralBinom n (by omega)
  contrapose! h
  have hu : centralBinom n ≤ (2*n)*((2*n)^sqrt (2*n)*4^(2*n/3)) := by
    apply upper_shift n (by omega)
    intro p hp hnp hp2
    have hlarge := h p hp
    have ho : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
    omega
  calc
    n * n.centralBinom ≤ n * ((2*n)*((2*n)^sqrt (2*n)*4^(2*n/3))) :=
      Nat.mul_le_mul_left _ hu
    _ = 2*n*n*(2*n)^sqrt (2*n)*4^(2*n/3) := by ring
    _ ≤ 4^n := nat_main_inequality hn

private theorem cover_shift {n : ℕ} (q) {p : ℕ} (prime_p : p.Prime)
    (covering : p < 2*q)
    (h : n < q → ∃ p : ℕ, p.Prime ∧ n+2 < p ∧ p < 2*n)
    (hn : n+2 < p) :
    ∃ p : ℕ, p.Prime ∧ n+2 < p ∧ p < 2*n := by
  by_cases hnq : n < q
  · exact h hnq
  · exact ⟨p,prime_p,hn,by omega⟩

/-- A prime in (q+2,2q), for every odd q≥7. In the signed label
application q is itself prime. -/
theorem signed_interval (q : ℕ) (hq7 : 7≤q) (hodd : Odd q) :
    ∃ m : ℕ, m.Prime ∧ q+2<m ∧ m<2*q := by
  rcases lt_or_ge q 1024 with h|h
  · refine cover_shift 763 (p:=1523) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 386 (p:=769) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 196 (p:=389) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 101 (p:=199) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 56 (p:=109) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 32 (p:=61) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 20 (p:=37) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 13 (p:=23) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 10 (p:=17) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    refine cover_shift 8 (p:=13) (by norm_num1) (by norm_num1) ?_ (by omega)
    intro h
    exact ⟨11,by norm_num1,by omega,by omega⟩
  · exact eventual_shift q h (Nat.odd_iff.mp hodd)

end CyclePilotStrongBertrand
#print axioms CyclePilotStrongBertrand.signed_interval
