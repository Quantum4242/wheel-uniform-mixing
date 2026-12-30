import CyclePilotRealLabel

open scoped BigOperators

namespace CyclePilotReduction

/-- Integer cyclic distance on the natural representative interval. -/
def intDistance (n i : ℕ) : ℤ :=
  min (i : ℤ) ((n : ℤ) - i)

/-- Distance sum on a full odd prime fibre, including all non-prime odd
quotients.  Induction removes the two outer endpoints and shifts every
remaining distance by exactly q. -/
theorem odd_fiber_distance_sum (q h r : ℕ) (hr : r < q) :
    ∑ l ∈ Finset.range (2*h+1), intDistance (q*(2*h+1)) (r+q*l) =
      (q : ℤ)*h*(h+1) + intDistance q r := by
  induction h with
  | zero => simp [intDistance]
  | succ h ih =>
      have hn : 2*(h+1)+1 = (2*h+2)+1 := by omega
      rw [hn, Finset.sum_range_succ,
        show 2*h+2 = (2*h+1)+1 by omega, Finset.sum_range_succ']
      have h0 : intDistance (q*((2*h+1)+1+1)) (r+q*0) = r := by
        unfold intDistance
        push_cast
        rw [min_eq_left]
        · ring
        · have h1 : (0 : ℤ) ≤ (q : ℤ) * (h : ℤ) := by positivity
          nlinarith
      have he : intDistance (q*((2*h+1)+1+1)) (r+q*((2*h+1)+1)) = (q : ℤ)-r := by
        unfold intDistance
        push_cast
        rw [min_eq_right]
        · ring
        · have h1 : (0 : ℤ) ≤ (q : ℤ) * (h : ℤ) := by positivity
          nlinarith
      have hmiddle (l : ℕ) :
          intDistance (q*((2*h+1)+1+1)) (r+q*(l+1)) =
            intDistance (q*(2*h+1)) (r+q*l) + q := by
        unfold intDistance
        push_cast
        have hleft : (r : ℤ) + q * (l + 1) = r + q*l + q := by ring
        have hright : (q : ℤ) * ((2*h+1)+1+1) - (r+q*(l+1)) =
            q*(2*h+1) - (r+q*l) + q := by ring
        rw [hright, hleft]
        exact min_add_add_right _ _ _
      rw [h0, he]
      simp_rw [hmiddle]
      rw [Finset.sum_add_distrib, ih]
      simp [Finset.sum_const, Finset.card_range]
      ring

/-- A concrete integer-valued label. Its full root-fibre sums vanish exactly
over the integers, not merely after reducing modulo n-1. -/
def oddDistanceLabel (q h i : ℕ) : ℤ :=
  ((2*h+1 : ℕ) : ℤ) * intDistance (q*(2*h+1)) i -
    intDistance q (i % q) - (q : ℤ)*h*(h+1)

theorem oddDistanceLabel_fiber_zero (q h r : ℕ) (hr : r < q) :
    ∑ l : Fin (2*h+1), oddDistanceLabel q h (r+q*l) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => oddDistanceLabel q h (r+q*l)) (2*h+1)]
  unfold oddDistanceLabel
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    odd_fiber_distance_sum q h r hr]
  simp [Finset.sum_const, Finset.card_range]
  ring

theorem intDistance_reflect {n i : ℕ} (hi : i < n) :
    intDistance n (reflectExponent n i) = intDistance n i := by
  by_cases h : i = 0
  · simp [h, reflectExponent, intDistance]
  · simp only [intDistance, reflectExponent, ite_eq_right h, Nat.cast_sub hi.le]
    rw [sub_sub_cancel]
    exact min_comm _ _

/-- Reflection symmetry survives reduction of the lower digit modulo q. -/
theorem intDistance_mod_reflect {q p i : ℕ} (hq : 0 < q) (hi : i < q*p) :
    intDistance q (reflectExponent (q*p) i % q) = intDistance q (i % q) := by
  by_cases h : i = 0
  · simp [h, reflectExponent]
  let a := i % q
  let b := (q*p-i) % q
  have ha : a < q := Nat.mod_lt _ hq
  have hb : b < q := Nat.mod_lt _ hq
  have hs : (a+b)%q=0 := by
    dsimp [a,b]
    rw [← Nat.add_mod, show i + (q*p-i) = q*p by omega]
    simp
  have hab : a+b=0 ∨ a+b=q := by
    by_cases hlt : a+b<q
    · left
      rwa [Nat.mod_eq_of_lt hlt] at hs
    · right
      rw [Nat.mod_eq_sub_mod (by omega : q≤a+b), Nat.mod_eq_of_lt (by omega)] at hs
      omega
  simp only [reflectExponent, ite_eq_right h]
  change intDistance q b = intDistance q a
  rcases hab with hab|hab
  · have : a=b := by omega
    rw [this]
  · unfold intDistance
    have h1 : (b : ℤ) = q-(a : ℤ) := by omega
    rw [h1, sub_sub_cancel]
    exact min_comm _ _

theorem oddDistanceLabel_reflect (q h i : ℕ) (hq : 0 < q)
    (hi : i < q*(2*h+1)) :
    oddDistanceLabel q h (reflectExponent (q*(2*h+1)) i) =
      oddDistanceLabel q h i := by
  unfold oddDistanceLabel
  rw [intDistance_reflect hi, intDistance_mod_reflect hq hi]

/-- Actual root-pair spectrum for every odd prime power preserves the explicit
integer distance label, and hence any finite reduction of that label. -/
theorem odd_prime_power_distance_label_preserved {h k : ℕ}
    (hp : Nat.Prime (2*h+1)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ ((2*h+1)^(k+1)))
    {κ : Type*} [Fintype κ]
    (i : κ → Fin ((2*h+1)^(k+1))) (a : κ → ℤ)
    (hz : ∑ j, (a j : ℚ) •
      (ζ ^ (i j : ℕ) + ζ ^ reflectExponent ((2*h+1)^(k+1)) (i j)) = 0) :
    ∑ j, a j • oddDistanceLabel ((2*h+1)^k) h (i j) = 0 := by
  have hd : Function.Injective (fun x : ℤ => (2 : ℤ) • x) := by
    intro x y hxy
    change (2 : ℤ)*x = 2*y at hxy
    omega
  apply prime_power_real_label_preserved hp hζ hd
    (oddDistanceLabel ((2*h+1)^k) h)
  · exact oddDistanceLabel_fiber_zero _ _
  · intro j hj
    exact oddDistanceLabel_reflect _ _ _ (pow_pos (by omega) _)
      (by simpa only [pow_succ] using hj)
  · exact hz

#print axioms odd_prime_power_distance_label_preserved
#print axioms intDistance_reflect
#print axioms intDistance_mod_reflect
#print axioms oddDistanceLabel_reflect
#print axioms odd_fiber_distance_sum
#print axioms oddDistanceLabel_fiber_zero

end CyclePilotReduction

