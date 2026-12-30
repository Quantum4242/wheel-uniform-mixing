import CyclePilotPrimePowerPhysical

/-! Signed prime-power labels, including the odd prime charge coordinate. -/
noncomputable section
namespace CyclePilotPrimePowerSigned
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotPrimePowerPhysical
open CyclePilotReduction

variable {h k : ℕ} [NeZero ((2*h+1)^(k+1))]

/-- A zero integer relation on the prime-power spectrum has charge zero
modulo its underlying odd prime. -/
theorem charge_word_relation (hp : Nat.Prime (2*h+1))
    {κ : Type*} [Fintype κ] (i : κ → ZMod ((2*h+1)^(k+1))) (a : κ → ℤ)
    (hz : ∑ j, a j • lam (i j) = 0) :
    ∑ j, (a j : ZMod (2*h+1)) = 0 := by
  let N := (2*h+1)^(k+1)
  let ζ : ℂ := CyclePilotFourier.χ (1 : ZMod N)
  let v : κ → Fin N := fun j => ⟨(i j).val, ZMod.val_lt _⟩
  have hzC : ∑ j, (a j : ℚ) • (ζ^(v j : ℕ) + ζ^reflectExponent N (v j)) = 0 := by
    have ht (j : κ) : ζ^(v j : ℕ) + ζ^reflectExponent N (v j) = (lam (i j) : ℂ) :=
      (lam_root_table (i j)).symm
    simp_rw [ht]
    simp only [Rat.smul_def, zsmul_eq_mul] at hz ⊢
    exact_mod_cast hz
  have hodd : Odd (2*h+1) := ⟨h, by ring⟩
  have hu : IsUnit (2 : ZMod (2*h+1)) :=
    (ZMod.isUnit_iff_coprime 2 _).2 hodd.coprime_two_left
  have hd : Function.Injective (fun x : ZMod (2*h+1) => (2 : ℤ) • x) := by
    intro x y hxy
    obtain ⟨u, hu⟩ := hu
    have he : (2 : ZMod (2*h+1))*x = 2*y := by
      simpa [two_zsmul, two_mul] using hxy
    rw [← hu] at he
    have hh := congrArg (fun z : ZMod (2*h+1) => (↑u⁻¹ : ZMod (2*h+1))*z) he
    simpa [← mul_assoc] using hh
  have hf : ∀ r < (2*h+1)^k,
      ∑ l : Fin (2*h+1), (1 : ZMod (2*h+1)) = 0 := by
    intros
    simp [Fintype.card_fin]
  have hh := prime_power_real_label_preserved hp
    (char_one_primitive (N := N)) hd (fun _ => (1 : ZMod (2*h+1))) hf
    (fun _ _ => rfl) v a hzC
  simpa [zsmul_eq_mul] using hh

/-- The odd-spectrum label and its charge coordinate preserve all integer
relations, including signed linear combinations of spectral entries. -/
theorem signed_word_relation (hp : Nat.Prime (2*h+1))
    {κ : Type*} [Fintype κ] (i : κ → ZMod ((2*h+1)^(k+1)))
    (s a : κ → ℤ)
    (hz : ∑ j, a j • (s j • lam (i j)) = 0) :
    ∑ j, a j • (s j • (primePowerLabel (i j), (1 : ZMod (2*h+1)))) = 0 := by
  have hz' : ∑ j, (a j * s j) • lam (i j) = 0 := by
    simpa only [mul_zsmul] using hz
  have h₁ := prime_power_label_word_relation hp i (fun j => a j * s j) hz'
  have h₂ := charge_word_relation hp i (fun j => a j * s j) hz'
  rw [Prod.ext_iff]
  constructor
  · simpa [Prod.fst_sum, Prod.smul_fst, mul_zsmul, mul_assoc] using h₁
  · simpa [Prod.snd_sum, Prod.smul_snd, mul_zsmul, zsmul_eq_mul] using h₂

#print axioms charge_word_relation
#print axioms signed_word_relation
end CyclePilotPrimePowerSigned
