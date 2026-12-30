import CyclePilotOddGapCount
import CyclePilotOddDistanceInjective

/-! Physical prime-power cycle spectrum and its strict finite spectral label. -/
noncomputable section
namespace CyclePilotPrimePowerPhysical
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation
open CyclePilotOddGapCount CyclePilotReduction

variable {N : ℕ} [NeZero N]

/-- Powers of the fundamental physical Fourier character. -/
theorem char_pow_nat (j : ℕ) : (χ (1 : ZMod N)) ^ j = χ (j : ZMod N) := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

/-- The fundamental physical Fourier character is a primitive Nth root. -/
theorem char_one_primitive : IsPrimitiveRoot (χ (1 : ZMod N)) N := by
  constructor
  · rw [char_pow_nat, ZMod.natCast_self]
    exact (ZMod.stdAddChar (N := N)).map_zero_eq_one
  · intro j hj
    rw [char_pow_nat, ← map_zero_eq_one (ZMod.stdAddChar (N := N))] at hj
    have h : (j : ZMod N) = 0 := ZMod.injective_stdAddChar hj
    exact (ZMod.natCast_eq_zero_iff _ _).mp h

theorem cast_reflect (a : ZMod N) :
    (reflectExponent N a.val : ZMod N) = -a := by
  by_cases hz : a.val = 0
  · have ha : a = 0 := by rw [← ZMod.natCast_zmod_val a, hz]; simp
    simp [reflectExponent, ha]
  · simp only [reflectExponent, ite_eq_right hz]
    rw [Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem val_neg_reflect (a : ZMod N) :
    (-a).val = reflectExponent N a.val := by
  rw [← cast_reflect a, ZMod.val_natCast_of_lt (reflectExponent_lt (ZMod.val_lt a))]

/-- Real spectral coordinates equal the two-root natural exponent table. -/
theorem lam_root_table (a : ZMod N) :
    (lam a : ℂ) = (χ (1 : ZMod N)) ^ a.val +
      (χ (1 : ZMod N)) ^ reflectExponent N a.val := by
  rw [char_pow_nat, char_pow_nat, ZMod.natCast_zmod_val, cast_reflect, ← eigenvalue_real]
  rfl

def representative (a : ZMod N) : ℕ := min a.val (N-a.val)

theorem representative_half (hodd : Odd N) (a : ZMod N) :
    2 * representative a < N := by
  have ha := ZMod.val_lt a
  obtain ⟨t, ht⟩ := hodd
  unfold representative
  by_cases h : a.val ≤ N-a.val
  · rw [min_eq_left h]; omega
  · rw [min_eq_right (le_of_not_ge h)]; omega

theorem cast_representative (a : ZMod N) :
    (representative a : ZMod N) = a ∨ (representative a : ZMod N) = -a := by
  unfold representative
  by_cases h : a.val ≤ N-a.val
  · left; rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right
    rw [min_eq_right (le_of_not_ge h), Nat.cast_sub (ZMod.val_lt a).le,
      ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem representative_eq_reflect_pair (a b : ZMod N)
    (he : representative a = representative b) : a=b ∨ a = -b := by
  rcases cast_representative a with ha|ha <;>
    rcases cast_representative b with hb|hb <;> rw [he] at ha
  · exact Or.inl (ha.symm.trans hb)
  · exact Or.inr (ha.symm.trans hb)
  · right; linear_combination ha - hb
  · left; linear_combination ha - hb

/-- Integer word with +1 at a and −1 at b. -/
def differenceWord (a b i : ZMod N) : ℤ :=
  (if i=a then 1 else 0) - (if i=b then 1 else 0)

theorem differenceWord_sum {A : Type*} [AddCommGroup A] (f : ZMod N → A) (a b : ZMod N) :
    ∑ i, differenceWord a b i • f i = f a - f b := by
  classical
  have he (i : ZMod N) : differenceWord a b i • f i =
      (if i=a then f i else 0) - (if i=b then f i else 0) := by
    unfold differenceWord
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

section PrimePower
variable {h k : ℕ} [NeZero ((2*h+1)^(k+1))]

/-- The actual finite spectral label in the cyclic group of order N−1. -/
def primePowerLabel (a : ZMod ((2*h+1)^(k+1))) : ZMod ((2*h+1)^(k+1)-1) :=
  (oddDistanceLabel ((2*h+1)^k) h a.val : ℤ)

/-- Every finite integer word relation on the physical real spectrum is
preserved by the finite spectral label. -/
theorem prime_power_label_word_relation (hp : Nat.Prime (2*h+1))
    {κ : Type*} [Fintype κ] (i : κ → ZMod ((2*h+1)^(k+1))) (a : κ → ℤ)
    (hz : ∑ j, a j • lam (i j) = 0) :
    ∑ j, a j • primePowerLabel (i j) = 0 := by
  let N := (2*h+1)^(k+1)
  let ζ : ℂ := χ (1 : ZMod N)
  let v : κ → Fin N := fun j => ⟨(i j).val, ZMod.val_lt _⟩
  have hzC : ∑ j, (a j : ℚ) • (ζ^(v j : ℕ) + ζ^reflectExponent N (v j)) = 0 := by
    have ht (j : κ) : ζ^(v j : ℕ) + ζ^reflectExponent N (v j) = (lam (i j) : ℂ) :=
      (lam_root_table (i j)).symm
    simp_rw [ht]
    simp only [Rat.smul_def, zsmul_eq_mul] at hz ⊢
    exact_mod_cast hz
  have hzI := odd_prime_power_distance_label_preserved hp
    (char_one_primitive (N := N)) v a hzC
  have hw := congrArg (fun z : ℤ => (z : ZMod (N-1))) hzI
  simpa [primePowerLabel, v, zsmul_eq_mul, Int.cast_sum, Int.cast_mul] using hw

theorem prime_power_label_reflect (a : ZMod ((2*h+1)^(k+1))) :
    primePowerLabel (-a) = primePowerLabel a := by
  unfold primePowerLabel
  rw [val_neg_reflect]
  have ha : a.val < (2*h+1)^k * (2*h+1) := by
    simpa only [pow_succ] using ZMod.val_lt a
  have hr : reflectExponent ((2*h+1)^(k+1)) a.val =
      reflectExponent ((2*h+1)^k*(2*h+1)) a.val :=
    congrArg (fun n => reflectExponent n a.val) (pow_succ (2*h+1) k)
  rw [hr, oddDistanceLabel_reflect _ _ _ (pow_pos (by omega) _) ha]

theorem label_representative (a : ZMod ((2*h+1)^(k+1))) :
    (oddDistanceLabel ((2*h+1)^k) h (representative a) : ZMod ((2*h+1)^(k+1)-1)) =
      primePowerLabel a := by
  unfold representative primePowerLabel
  by_cases ha : a.val ≤ (2*h+1)^(k+1)-a.val
  · rw [min_eq_left ha]
  · rw [min_eq_right (le_of_not_ge ha)]
    have hz : a.val ≠ 0 := by omega
    have hi : a.val < (2*h+1)^k * (2*h+1) := by
      simpa only [pow_succ] using ZMod.val_lt a
    have hh := oddDistanceLabel_reflect ((2*h+1)^k) h a.val (pow_pos (by omega) _) hi
    simp only [reflectExponent, ite_eq_right hz, ← pow_succ] at hh
    rw [hh]

/-- Finite spectral labels distinguish exactly the distinct physical
eigenvalues, hence do not falsely identify any unequal pair. -/
theorem prime_power_label_eq_iff_lam_eq (hp : Nat.Prime (2*h+1))
    (a b : ZMod ((2*h+1)^(k+1))) :
    primePowerLabel a = primePowerLabel b ↔ lam a = lam b := by
  have hh : 0 < h := by have := hp.two_le; omega
  have hodd : Odd ((2*h+1)^(k+1)) := (show Odd (2*h+1) from ⟨h, by ring⟩).pow
  constructor
  · intro he
    rw [← label_representative a, ← label_representative b] at he
    have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp he
    have ha := representative_half hodd a
    have hb := representative_half hodd b
    have hN : 0 < (2*h+1)^(k+1) := pow_pos (by omega) _
    have hmod : (((2*h+1)^(k+1)-1 : ℕ):ℤ) = (((2*h+1)^k:ℕ):ℤ)*(2*(h:ℤ)+1)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ (2*h+1)^(k+1)), pow_succ, Nat.cast_mul]
      push_cast
      ring
    rw [hmod] at hm
    have hr : representative a = representative b :=
      oddDistanceLabel_mod_injective (pow_pos (by omega) _) hh
        (by simpa only [pow_succ] using ha) (by simpa only [pow_succ] using hb) hm
    exact (lam_eq_iff _ _).2 (representative_eq_reflect_pair a b hr)
  · intro he
    rcases (lam_eq_iff a b).1 he with h1|h2
    · rw [h1]
    · rw [h2, prime_power_label_reflect]

/-- Every physical positive absolute Bohr gap has an integer word whose
finite spectral label is nonzero. -/
theorem gap_positive_word (hp : Nat.Prime (2*h+1)) (v : ℝ)
    (hv : v ∈ gapFrequencies ((2*h+1)^(k+1))) :
    ∃ w : ZMod ((2*h+1)^(k+1)) → ℤ,
      (∑ i, w i • lam i) = v ∧ (∑ i, w i • primePowerLabel i) ≠ 0 := by
  classical
  unfold gapFrequencies at hv
  obtain ⟨himage, hpos⟩ := Finset.mem_filter.mp hv
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp himage
  have hn : lam (p.2+p.1) ≠ lam p.2 := by
    intro he
    rw [he, sub_self, abs_zero] at hpos
    exact (lt_irrefl 0) hpos
  have htag : primePowerLabel (p.2+p.1) ≠ primePowerLabel p.2 :=
    fun h => hn ((prime_power_label_eq_iff_lam_eq hp _ _).mp h)
  by_cases h : 0 ≤ lam (p.2+p.1) - lam p.2
  · refine ⟨differenceWord (p.2+p.1) p.2, ?_, ?_⟩
    · rw [differenceWord_sum, abs_of_nonneg h]
    · rwa [differenceWord_sum, sub_ne_zero]
  · refine ⟨differenceWord p.2 (p.2+p.1), ?_, ?_⟩
    · rw [differenceWord_sum, abs_of_neg (lt_of_not_ge h)]
      ring
    · rw [differenceWord_sum, sub_ne_zero]
      exact Ne.symm htag

end PrimePower

/-- Sum of nontrivial standard characters at a nonzero group element. -/
theorem nontrivial_character_sum (x : ZMod N) (hx : x ≠ 0) :
    ∑ s ∈ (Finset.univ : Finset (ZMod N)).erase 0, χ (x*s) = -1 := by
  classical
  have hall : ∑ s : ZMod N, χ (x*s) = 0 := by
    rw [characterSum, ite_eq_right hx]
  have he := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod N)))
    (f := fun s => χ (x*s)) (Finset.mem_univ 0)
  simp only [mul_zero, map_zero_eq_one] at he
  rw [hall] at he
  linear_combination he

/-- Uniform nontrivial-character mean, with positive Haar slack calculation. -/
theorem nontrivial_character_average (_hN : 2 ≤ N) (x : ZMod N) (hx : x ≠ 0) :
    (∑ s ∈ (Finset.univ : Finset (ZMod N)).erase 0, χ (x*s)) / ((N : ℂ)-1) =
      -1 / ((N : ℂ)-1) := by rw [nontrivial_character_sum x hx]

theorem slack_identity (m : ℝ) (hm : 1 < m) :
    (1-1/m)*(-1/(m-1)) = -1/m := by
  field_simp [ne_of_gt (lt_trans zero_lt_one hm), ne_of_gt (sub_pos.mpr hm)]

#print axioms char_one_primitive
#print axioms cast_reflect
#print axioms lam_root_table
#print axioms representative_half
#print axioms cast_representative
#print axioms representative_eq_reflect_pair
#print axioms differenceWord_sum
#print axioms gap_positive_word
#print axioms prime_power_label_word_relation
#print axioms prime_power_label_reflect
#print axioms label_representative
#print axioms prime_power_label_eq_iff_lam_eq
#print axioms nontrivial_character_sum
#print axioms nontrivial_character_average
#print axioms slack_identity
end CyclePilotPrimePowerPhysical
