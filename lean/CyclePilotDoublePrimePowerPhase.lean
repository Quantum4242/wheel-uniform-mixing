import CyclePilotPrimePowerCharacterUAM
import CyclePilotEvenGapCount

/-! Independent charge characters suppress cross-sign correlations. -/
noncomputable section
namespace CyclePilotDoublePrimePowerPhase
open scoped BigOperators
open Finset AddChar CyclePilotCharacterWindow CyclePilotPrimePowerCharacterUAM
open CyclePilotPrimePowerPhysical CyclePilotFourier CyclePilotCorrelation CyclePilotDoubleOddSpectrum

variable {M p : ℕ} [NeZero M] [NeZero p]

def productCircle (s : ZMod M) (t : ZMod p) : AddChar (ZMod M × ZMod p) Circle where
  toFun x := scaledCircle s x.1 * scaledCircle t x.2
  map_zero_eq_one' := by simp [scaledCircle]
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add_eq_mul]
    ac_rfl

theorem ch_product (s : ZMod M) (t : ZMod p) (x : ZMod M × ZMod p) :
    ch (productCircle s t) x = ch (scaledCircle s) x.1 * ch (scaledCircle t) x.2 := by
  exact Circle.coe_mul _ _

abbrev PhaseIndex (M p : ℕ) := {s : ZMod M // s ≠ 0} × ZMod p

def phaseWeight (M p : ℕ) : ℝ := 1/(((M:ℝ)-1)*(p:ℝ))

theorem full_ch_sum (x : ZMod p) :
    ∑ t : ZMod p, ch (scaledCircle t) x = if x=0 then (p:ℂ) else 0 := by
  change ∑ t : ZMod p, CyclePilotFourier.χ (x*t) = _
  rw [characterSum]

theorem nontrivial_ch_sum (x : ZMod M) (hx : x ≠ 0) :
    ∑ s : {s : ZMod M // s ≠ 0}, ch (scaledCircle s.val) x = -1 := by
  classical
  change ∑ s : {s : ZMod M // s ≠ 0}, CyclePilotFourier.χ (x*s.val) = -1
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (ZMod M)).erase 0, CyclePilotFourier.χ (x*s) :=
      (Finset.sum_subtype _ (by simp) (fun s => CyclePilotFourier.χ (x*s))).symm
    _ = -1 := nontrivial_character_sum x hx

theorem phaseWeight_mass (hM : 2 ≤ M) :
    ∑ j : PhaseIndex M p, phaseWeight M p = 1 := by
  classical
  have hMR : (2:ℝ)≤M := by exact_mod_cast hM
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp [phaseWeight, PhaseIndex, Fintype.card_prod, nontrivial_card, ZMod.card, Nat.cast_sub (by omega : 1≤M)]
  field_simp [show (M:ℝ)-1 ≠ 0 by linarith]
  <;> ring

theorem phase_mean_cross (x : ZMod M × ZMod p) (hx : x.2 ≠ 0) :
    (∑ j : PhaseIndex M p, phaseWeight M p * (ch (productCircle j.1.val j.2) x).re) = 0 := by
  classical
  have hc : ∑ j : PhaseIndex M p, ch (productCircle j.1.val j.2) x = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [ch_product, ← mul_sum, full_ch_sum, if_neg hx]
    simp
  rw [← mul_sum, ← Complex.re_sum, hc, Complex.zero_re, mul_zero]

theorem phase_mean_same (hM : 2 ≤ M) (x : ZMod M × ZMod p)
    (hx : x.1 ≠ 0) (hy : x.2 = 0) :
    (∑ j : PhaseIndex M p, phaseWeight M p * (ch (productCircle j.1.val j.2) x).re) = -1/((M:ℝ)-1) := by
  classical
  have hc : ∑ j : PhaseIndex M p, ch (productCircle j.1.val j.2) x = -(p:ℂ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [ch_product, ← mul_sum, full_ch_sum, if_pos hy, ← sum_mul, nontrivial_ch_sum _ hx]
    ring
  rw [← mul_sum, ← Complex.re_sum, hc]
  have hMR : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp [phaseWeight]
  field_simp
  <;> ring

#print axioms phaseWeight_mass
#print axioms phase_mean_cross
#print axioms phase_mean_same
end CyclePilotDoublePrimePowerPhase
