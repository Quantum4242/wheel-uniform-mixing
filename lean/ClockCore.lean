import MomentCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational

namespace ProductResonance
open scoped Real

theorem cos_two_pi_over_three : Real.cos (2*Real.pi/3) = -1/2 := by
  rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem negative_half_integer_clock (x : ℝ) (hx : Real.cos x = -1/2) :
    ∃ h : ℤ, h % 3 ≠ 0 ∧ x = 2*(h : ℝ)*Real.pi/3 := by
  have he : Real.cos (2*Real.pi/3) = Real.cos x := by rw [cos_two_pi_over_three,hx]
  obtain ⟨k,hk⟩ := Real.cos_eq_cos_iff.mp he
  rcases hk with hk | hk
  · refine ⟨3*k+1, by omega, ?_⟩
    rw [hk]; push_cast; ring
  · refine ⟨3*k-1, by omega, ?_⟩
    rw [hk]; push_cast; ring

theorem negative_one_integer_clock (x : ℝ) (hx : Real.cos x = -1) :
    ∃ h : ℤ, h % 2 = 1 ∧ x = (h : ℝ)*Real.pi := by
  obtain ⟨k,hk⟩ := Real.cos_eq_neg_one_iff.mp hx
  refine ⟨2*k+1, by omega, ?_⟩
  rw [← hk]; push_cast; ring

theorem clockAB_disjoint (t : ℝ) (ha : Real.cos (4*t) = -1)
    (hb : Real.cos (3*t) = -1/2) : False := by
  obtain ⟨h,hh,ha⟩ := negative_one_integer_clock _ ha
  obtain ⟨j,_,hb⟩ := negative_half_integer_clock _ hb
  have he : (((9*h-8*j : ℤ) : ℝ))*Real.pi = 0 := by
    push_cast
    linear_combination -9*ha+12*hb
  have hz := (mul_eq_zero.mp he).resolve_right Real.pi_ne_zero
  have hz' : 9*h-8*j=0 := by exact_mod_cast hz
  omega

private theorem sqrt_three_irrational : Irrational (Real.sqrt 3) := by
  simpa using (Nat.prime_three.irrational_sqrt)

theorem clockAC_disjoint (t : ℝ) (ha : Real.cos (4*t) = -1)
    (hc : Real.cos (Real.sqrt 3*t) = -1/2) : False := by
  obtain ⟨h,hh,ha⟩ := negative_one_integer_clock _ ha
  obtain ⟨j,_,hc⟩ := negative_half_integer_clock _ hc
  have he : (((3*h:ℤ):ℝ)*Real.sqrt 3 - ((8*j:ℤ):ℝ))*Real.pi = 0 := by
    push_cast
    linear_combination -3*Real.sqrt 3*ha + 12*hc
  have hz := (mul_eq_zero.mp he).resolve_right Real.pi_ne_zero
  have hn : (3*h:ℤ) ≠ 0 := by omega
  apply sqrt_three_irrational.ne_rational (8*j) (3*h)
  apply (eq_div_iff (by exact_mod_cast hn)).mpr
  linarith

theorem clockBC_disjoint (t : ℝ) (hb : Real.cos (3*t) = -1/2)
    (hc : Real.cos (Real.sqrt 3*t) = -1/2) : False := by
  obtain ⟨h,hh,hb⟩ := negative_half_integer_clock _ hb
  obtain ⟨j,_,hc⟩ := negative_half_integer_clock _ hc
  have he : (((h:ℤ):ℝ)*Real.sqrt 3 - ((3*j:ℤ):ℝ))*Real.pi = 0 := by
    push_cast
    linear_combination -(3/2)*Real.sqrt 3*hb+(9/2)*hc
  have hz := (mul_eq_zero.mp he).resolve_right Real.pi_ne_zero
  have hn : h ≠ 0 := by omega
  apply sqrt_three_irrational.ne_rational (3*j) h
  apply (eq_div_iff (by exact_mod_cast hn)).mpr
  linarith

/-- The three forced clocks are pairwise disjoint for one common observation. -/
theorem active_clock_obstruction {A B C : Prop} (t : ℝ)
    (ha : A → Real.cos (4*t) = -1)
    (hb : B → Real.cos (3*t) = -1/2)
    (hc : C → Real.cos (Real.sqrt 3*t) = -1/2) :
    ¬ (A ∧ B) ∧ ¬ (A ∧ C) ∧ ¬ (B ∧ C) := by
  exact ⟨fun h => clockAB_disjoint t (ha h.1) (hb h.2),
    fun h => clockAC_disjoint t (ha h.1) (hc h.2),
    fun h => clockBC_disjoint t (hb h.1) (hc h.2)⟩

end ProductResonance

#print axioms ProductResonance.negative_half_integer_clock
#print axioms ProductResonance.negative_one_integer_clock
#print axioms ProductResonance.clockAB_disjoint
#print axioms ProductResonance.clockAC_disjoint
#print axioms ProductResonance.clockBC_disjoint
#print axioms ProductResonance.active_clock_obstruction


