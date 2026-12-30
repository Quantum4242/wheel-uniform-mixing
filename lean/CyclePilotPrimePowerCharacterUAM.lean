import CyclePilotPrimePowerPhysical
import CyclePilotPhaseSynthesis

/-! Complete physical odd prime-power UAM via the verified finite character
window synthesis. -/
noncomputable section
namespace CyclePilotPrimePowerCharacterUAM
open Finset AddChar
open CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount CyclePilotPrimePowerPhysical
open CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotCharacterWindow CyclePilotPhaseSynthesis

variable {M : ℕ} [NeZero M]

def scaledCircle (s : ZMod M) : AddChar (ZMod M) Circle where
  toFun x := ZMod.toCircle (x*s)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [add_mul, map_add_eq_mul]

theorem nontrivial_card : Fintype.card {s : ZMod M // s ≠ 0} = M-1 := by
  classical
  rw [Fintype.card_subtype_compl]
  simp [ZMod.card]

theorem nontrivial_ch_re_sum (x : ZMod M) (hx : x ≠ 0) :
    ∑ s : {s : ZMod M // s ≠ 0}, (ch (scaledCircle s.val) x).re = -1 := by
  classical
  have hc : ∑ s : {s : ZMod M // s ≠ 0}, ch (scaledCircle s.val) x = -1 := by
    change ∑ s : {s : ZMod M // s ≠ 0}, (ZMod.toCircle (x*s.val) : ℂ) = -1
    simp only [← ZMod.stdAddChar_apply]
    calc
      _ = ∑ s ∈ (Finset.univ : Finset (ZMod M)).erase 0, ZMod.stdAddChar (x*s) :=
        (Finset.sum_subtype _ (by simp) (fun s => ZMod.stdAddChar (x*s))).symm
      _ = -1 := nontrivial_character_sum x hx
  have hr := congrArg Complex.re hc
  simpa [Complex.re_sum] using hr

/-- The physical odd prime-power cycle admits an exact finite distribution
on strictly positive times. -/
theorem finiteUniform_primePower {h k : ℕ} [NeZero ((2*h+1)^(k+1))]
    (hp : Nat.Prime (2*h+1)) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod ((2*h+1)^(k+1)),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / ((2*h+1)^(k+1) : ℕ) := by
  classical
  let N := (2*h+1)^(k+1)
  have hp3 : 3 ≤ 2*h+1 := by have := hp.two_le; omega
  have hN : 3 ≤ N := by
    dsimp [N]
    rw [pow_succ]
    exact hp3.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have hodd : Odd N := (show Odd (2*h+1) from ⟨h, by ring⟩).pow
  let M := N-1
  have hM : 2 ≤ M := by dsimp [M]; omega
  let _ : NeZero M := ⟨by omega⟩
  let g : ZMod N → ZMod M := primePowerLabel
  let a : ZMod N → ℝ := lam
  have hs : sound a g := by
    intro w hw
    apply prime_power_label_word_relation hp id w
    simpa [freq, a, zsmul_eq_mul] using hw
  let Ω := gapFrequencies N
  have hwords : ∀ v ∈ Ω, ∃ w : ZMod N → ℤ, freq a w = v ∧ tag g w ≠ 0 := by
    intro v hv
    obtain ⟨w, hw, hw'⟩ := gap_positive_word hp v hv
    exact ⟨w, by simpa [freq, a, zsmul_eq_mul] using hw, hw'⟩
  choose w hw using hwords
  let words : ℝ → ZMod N → ℤ := fun v => if hv : v∈Ω then w v hv else 0
  have hwf (v : ℝ) (hv : v ∈ Ω) : freq a (words v) = v := by
    simpa [words, hv] using (hw v hv).1
  have hwt (v : ℝ) (hv : v ∈ Ω) : tag g (words v) ≠ 0 := by
    simpa [words, hv] using (hw v hv).2
  let J := {s : ZMod M // s ≠ 0}
  let χ : J → AddChar (ZMod M) Circle := fun s => scaledCircle s.val
  let q : J → ℝ := fun _ => 1/((M : ℝ)-1)
  let ε : ℝ := 1/(M : ℝ)
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hden : (M : ℝ)-1 ≠ 0 := ne_of_gt (by linarith)
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    exact div_nonneg (by norm_num) (by linarith)
  have hqm : ∑ j, q j = 1 := by
    simp [q, J, Nat.cast_sub (by omega : 1 ≤ M)]
    exact div_self hden
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by dsimp [ε]; apply (div_le_iff₀ (by linarith : (0:ℝ)<M)).2; nlinarith
  have hpos : ∀ v ∈ Ω, 0 < v := gapFrequencies_pos
  obtain ⟨P, hPct, hPpos, hPmom⟩ := positive_phase_density a g hs χ q hq hqm ε hε hε1 Ω words hpos hwf
  have hc (v : ℝ) (hv : v∈Ω) : moment P v = -1/((N : ℝ)-1) := by
    rw [hPmom v hv]
    unfold target
    change (1-ε) * ∑ j : J, (1/((M:ℝ)-1)) * (ch (scaledCircle j.val) (tag g (words v))).re =
      -1/((N:ℝ)-1)
    rw [← Finset.mul_sum, nontrivial_ch_re_sum _ (hwt v hv)]
    rw [show 1 / ((M:ℝ)-1) * (-1) = -1/((M:ℝ)-1) by ring]
    rw [show ε = 1/(M:ℝ) by rfl, slack_identity _ (by linarith)]
    congr 1
    dsimp [M]
    exact Nat.cast_sub (by omega)
  apply finiteUniform_odd_constant hN hodd P 0 hPct hPpos
  have hh : ∑ v ∈ gapFrequencies N, |(-1/((N:ℝ)-1)) - moment P v| = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [hc v hv, sub_self, abs_zero]
  rw [hh, mul_zero]

#print axioms nontrivial_card
#print axioms nontrivial_ch_re_sum
#print axioms finiteUniform_primePower
end CyclePilotPrimePowerCharacterUAM
