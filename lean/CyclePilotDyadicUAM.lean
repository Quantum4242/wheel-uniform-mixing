import CyclePilotDyadicSound
import CyclePilotEvenPhaseReadout

/-! Exact positive-time UAM for all C_(2^(k+3)), using one common signed
ordinal label and an independent Z2 parity charge. -/
noncomputable section
namespace CyclePilotDyadicUAM
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotCharacterWindow CyclePilotDoublePrimePowerPhase CyclePilotDyadicLabels CyclePilotEvenPhaseReadout

variable {b : ℕ} [NeZero (8*b)]

theorem finiteUniform_dyadic_core (hp : ∀ p : ℕ, Nat.Prime p → p ∣ 8*b → p=2) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (8*b),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (8*b : ℕ) := by
  classical
  have hb : 0<b := by have := NeZero.pos (8*b); omega
  let M := 2*b+1
  have hM : 2≤M := by dsimp [M]; omega
  letI : NeZero M := ⟨by omega⟩
  let g : ZMod (8*b) → ZMod M × ZMod 2 := label
  have hs : sound (fun x : ZMod (8*b) => lam x) g := dyadic_sound hp
  let J := PhaseIndex M 2
  let χ : J → AddChar (ZMod M × ZMod 2) Circle := fun j => productCircle j.1.val j.2
  let q : J → ℝ := fun _ => phaseWeight M 2
  let ε : ℝ := 1-((M:ℝ)-1)/(4*(b:ℝ)-1)
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1≤b)
  have hMR : (M:ℝ)=2*(b:ℝ)+1 := by simp [M]
  have hε : 0<ε := by
    dsimp [ε]
    rw [hMR]
    apply sub_pos.mpr
    apply (div_lt_one (by linarith : 0<4*(b:ℝ)-1)).2
    linarith
  have hε1 : ε≤1 := by
    dsimp [ε]
    rw [hMR]
    have h : 0≤(2*(b:ℝ)+1-1)/(4*(b:ℝ)-1) := div_nonneg (by linarith) (by linarith)
    linarith
  have hq : ∀ j, 0≤q j := by
    intro j
    dsimp [q,phaseWeight]
    rw [hMR]
    apply div_nonneg (by norm_num)
    exact mul_nonneg (by linarith) (by norm_num)
  have hqm : ∑ j,q j=1 := phaseWeight_mass hM
  have hphase (x y : ZMod (8*b)) (hz : lam x ≠ lam y) :
      (1-ε)*∑ j,q j*(ch (χ j) (g x-g y)).re =
        if x.val%2=y.val%2 then -1/(((4*b:ℕ):ℝ)-1) else 0 := by
    change (1-ε)* (∑ j : PhaseIndex M 2, phaseWeight M 2 *
      (ch (productCircle j.1.val j.2) (g x-g y)).re) = _
    by_cases he : x.val%2=y.val%2
    · have h1 : (g x-g y).1≠0 := by
        intro hh
        apply hz
        apply label_same_parity_eq x y he
        exact sub_eq_zero.mp hh
      have h2 : (g x-g y).2=0 := by simp [g,label,he]
      rw [phase_mean_same hM _ h1 h2,if_pos he]
      dsimp [ε]
      rw [hMR]
      push_cast
      field_simp [show 4*(b:ℝ)-1 ≠ 0 by linarith, show (b:ℝ) ≠ 0 by linarith]
      <;> ring
    · have h2 : (g x-g y).2≠0 := by
        simp only [g,label,Prod.snd_sub,sub_ne_zero]
        have hx : x.val%2=0 ∨ x.val%2=1 := by omega
        have hy : y.val%2=0 ∨ y.val%2=1 := by omega
        rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp_all
      rw [phase_mean_cross _ h2,if_neg he,mul_zero]
  exact finiteUniform_even_parity_order (N:=8*b) (m:=4*b) (by ring) (by omega)
    g hs χ q hq hqm ε hε hε1 hphase

theorem finiteUniform_dyadic (k : ℕ) [NeZero (2^(k+3))] :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (2^(k+3)),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (2^(k+3) : ℕ) := by
  have hn : 2^(k+3)=8*2^k := by rw [pow_add]; norm_num; ring
  letI : NeZero (8*2^k) := ⟨by positivity⟩
  have hp (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ 8*2^k) : p=2 := by
    rw [← hn] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  let P : ℕ → Prop := fun N => ∀ [NeZero N],
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N
  have hcore : P (8*2^k) := by
    dsimp [P]
    intro
    exact finiteUniform_dyadic_core (b:=2^k) hp
  rw [← hn] at hcore
  exact hcore

#print axioms finiteUniform_dyadic_core
#print axioms finiteUniform_dyadic
end CyclePilotDyadicUAM
