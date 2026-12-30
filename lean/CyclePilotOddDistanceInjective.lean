import CyclePilotOddDistance

open scoped BigOperators

namespace CyclePilotReduction

/-- A distance is 1-Lipschitz in the increasing natural residue. -/
theorem intDistance_lip_up (q r s : ℕ) (hrs : r ≤ s) :
    intDistance q s - intDistance q r ≤ (s : ℤ)-r := by
  unfold intDistance
  by_cases h : (r : ℤ) ≤ (q : ℤ)-r
  · rw [min_eq_left h]
    have := min_le_left (s : ℤ) ((q : ℤ)-s)
    omega
  · rw [min_eq_right (by omega : (q:ℤ)-r ≤ r)]
    have := min_le_right (s : ℤ) ((q : ℤ)-s)
    omega

def oddDistanceTag (q h i : ℕ) : ℤ :=
  ((i/q : ℕ) : ℤ) + ((2*h+1 : ℕ) : ℤ) * ((i%q : ℕ) : ℤ) -
    intDistance q (i%q)

theorem oddDistanceTag_quotient_bound {q h i : ℕ} (hq : 0 < q)
    (hi : 2*i < q*(2*h+1)) : i/q ≤ h := by
  have hs : (i : ℤ) = ((i%q:ℕ):ℤ) + (q:ℤ)*(i/q:ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div i q).symm
  have hi' : 2*(i : ℤ) < (q:ℤ)*(2*(h:ℤ)+1) := by exact_mod_cast hi
  by_contra hn
  have hh : 0 ≤ (q:ℤ)*(((i/q:ℕ):ℤ)-h-1) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

theorem oddDistanceTag_range {q h i : ℕ} (hq : 0 < q) (hh : 0 < h)
    (hi : 2*i < q*(2*h+1)) :
    0 ≤ oddDistanceTag q h i ∧ oddDistanceTag q h i < (q:ℤ)*(2*h+1)-1 := by
  have ha := oddDistanceTag_quotient_bound hq hi
  have ha' : ((i/q:ℕ):ℤ) ≤ h := by omega
  have hh' : (0:ℤ) < h := by omega
  have hr := Nat.mod_lt i hq
  have hd0 : 0 ≤ intDistance q (i%q) := by
    unfold intDistance
    exact le_min (by omega) (by omega)
  have hd1 : intDistance q (i%q) ≤ ((i%q:ℕ):ℤ) := min_le_left _ _
  have hmul : 0 ≤ (h:ℤ)*((i%q:ℕ):ℤ) := by positivity
  have hmul' : 0 ≤ (2*(h:ℤ)+1)*((q:ℤ)-((i%q:ℕ):ℤ)-1) :=
    mul_nonneg (by positivity) (by omega)
  unfold oddDistanceTag
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  constructor <;> nlinarith

theorem oddDistanceTag_injective {q h i j : ℕ} (hq : 0 < q) (hh : 0 < h)
    (hi : 2*i < q*(2*h+1)) (hj : 2*j < q*(2*h+1))
    (he : oddDistanceTag q h i = oddDistanceTag q h j) : i=j := by
  have hai := oddDistanceTag_quotient_bound hq hi
  have haj := oddDistanceTag_quotient_bound hq hj
  have hai' : ((i/q:ℕ):ℤ) ≤ h := by omega
  have haj' : ((j/q:ℕ):ℤ) ≤ h := by omega
  have h0i : 0 ≤ ((i/q:ℕ):ℤ) := by positivity
  have h0j : 0 ≤ ((j/q:ℕ):ℤ) := by positivity
  have hh' : (0:ℤ) < h := by omega
  unfold oddDistanceTag at he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at he
  have hr : i%q = j%q := by
    rcases lt_trichotomy (i%q) (j%q) with hl|heq|hg
    · have hd := intDistance_lip_up q (i%q) (j%q) hl.le
      have hm : 0 ≤ (h:ℤ)*((j%q:ℕ)-(i%q:ℕ)-1) :=
        mul_nonneg (by omega) (by omega)
      exfalso
      nlinarith
    · exact heq
    · have hd := intDistance_lip_up q (j%q) (i%q) hg.le
      have hm : 0 ≤ (h:ℤ)*((i%q:ℕ)-(j%q:ℕ)-1) :=
        mul_nonneg (by omega) (by omega)
      exfalso
      nlinarith
  rw [hr] at he
  have ha' : ((i/q:ℕ):ℤ) = ((j/q:ℕ):ℤ) := by linarith
  have ha : i/q=j/q := by omega
  rw [← Nat.mod_add_div i q, ← Nat.mod_add_div j q, hr, ha]

theorem oddDistanceLabel_decomposition {q h i : ℕ}
    (hi : 2*i < q*(2*h+1)) :
    oddDistanceLabel q h i =
      ((q:ℤ)*(2*h+1)-1)*(i/q:ℕ) + oddDistanceTag q h i -
        (q:ℤ)*h*(h+1) := by
  have hs : (i : ℤ) = ((i%q:ℕ):ℤ) + (q:ℤ)*(i/q:ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div i q).symm
  have hd : intDistance (q*(2*h+1)) i = i := by
    unfold intDistance
    rw [min_eq_left]
    have hi' : 2*(i:ℤ) < (q:ℤ)*(2*(h:ℤ)+1) := by exact_mod_cast hi
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith
  unfold oddDistanceLabel oddDistanceTag
  rw [hd]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  linear_combination (2*(h:ℤ)+1)*hs

/-- Exact injectivity after reduction modulo n−1, on the nonnegative
half-spectrum representatives. No computation depending on n. -/
theorem oddDistanceLabel_mod_injective {q h i j : ℕ}
    (hq : 0 < q) (hh : 0 < h)
    (hi : 2*i < q*(2*h+1)) (hj : 2*j < q*(2*h+1))
    (he : oddDistanceLabel q h i ≡ oddDistanceLabel q h j
      [ZMOD (q:ℤ)*(2*h+1)-1]) : i=j := by
  have hfi := oddDistanceLabel_decomposition hi
  have hfj := oddDistanceLabel_decomposition hj
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp he
  have hb : oddDistanceTag q h j = oddDistanceTag q h i +
      ((q:ℤ)*(2*h+1)-1)*(t+(i/q:ℕ)-(j/q:ℕ)) := by
    linear_combination ht + hfi - hfj
  have hmod := Int.modEq_iff_add_fac.mpr ⟨_, hb⟩
  have hi' := oddDistanceTag_range hq hh hi
  have hj' := oddDistanceTag_range hq hh hj
  have he' := Int.ModEq.eq hmod
  rw [Int.emod_eq_of_lt hi'.1 hi'.2, Int.emod_eq_of_lt hj'.1 hj'.2] at he'
  exact oddDistanceTag_injective hq hh hi hj he'

theorem odd_double_annihilation {A : Type*} [AddCommGroup A] (x : A) (k : ℕ)
    (h₂ : (2 : ℕ) • x = 0) (hodd : (2*k+1) • x = 0) : x = 0 := by
  rw [add_nsmul, one_nsmul, mul_nsmul, h₂, nsmul_zero, zero_add] at hodd
  exact hodd

#print axioms intDistance_lip_up
#print axioms oddDistanceTag_quotient_bound
#print axioms oddDistanceTag_range
#print axioms oddDistanceTag_injective
#print axioms oddDistanceLabel_decomposition
#print axioms oddDistanceLabel_mod_injective
#print axioms odd_double_annihilation

end CyclePilotReduction

