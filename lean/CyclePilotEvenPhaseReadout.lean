import CyclePilotEvenGapCount
import CyclePilotPhaseSynthesis

/-! A reusable physical readout criterion for a character law on the parity
sectors of any even cycle. -/
noncomputable section
namespace CyclePilotEvenPhaseReadout
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotPrimePowerPhysical CyclePilotEvenGapCount
open CyclePilotCharacterWindow CyclePilotPhaseSynthesis CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotMomentInterface

variable {m : ℕ} [NeZero (2*m)]
variable {G J : Type*} [AddCommGroup G] [Fintype J]

theorem finiteUniform_even_parity (hm : 2 ≤ m) (g : ZMod (2*m) → G)
    (hs : sound (fun x : ZMod (2*m) => lam x) g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0≤q j) (hqm : ∑ j,q j=1)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1)
    (hphase : ∀ x y : ZMod (2*m), lam x ≠ lam y →
      (1-ε) * ∑ j, q j * (ch (χ j) (g x-g y)).re =
        if x.val%2=y.val%2 then -1/((m:ℝ)-1) else 0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (2*m),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (2*m : ℕ) := by
  classical
  have hn : 3 ≤ 2*m := by omega
  let a : ZMod (2*m) → ℝ := lam
  let Ω := gapFrequencies (2*m)
  have hwords : ∀ v ∈ Ω, ∃ w : ZMod (2*m) → ℤ, freq a w = v := by
    intro v hv
    unfold Ω gapFrequencies at hv
    obtain ⟨himage, hpos⟩ := Finset.mem_filter.mp hv
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp himage
    by_cases h : 0 ≤ lam (d.2+d.1)-lam d.2
    · refine ⟨differenceWord (d.2+d.1) d.2, ?_⟩
      rw [abs_of_nonneg h]
      simpa [freq,a,zsmul_eq_mul] using differenceWord_sum lam (d.2+d.1) d.2
    · refine ⟨differenceWord d.2 (d.2+d.1), ?_⟩
      rw [abs_of_neg (lt_of_not_ge h), neg_sub]
      simpa [freq,a,zsmul_eq_mul] using differenceWord_sum lam d.2 (d.2+d.1)
  choose w hw using hwords
  let words : ℝ → ZMod (2*m) → ℤ := fun v => if hv : v∈Ω then w v hv else 0
  have hwf (v : ℝ) (hv : v ∈ Ω) : freq a (words v) = v := by simpa [words,hv] using hw v hv
  obtain ⟨P,hPct,hPpos,hPmom⟩ :=
    positive_phase_density a g hs χ q hq hqm ε hε hε1 Ω words gapFrequencies_pos hwf
  have hpair (x y : ZMod (2*m)) (hz : lam x ≠ lam y) :
      moment P (lam x-lam y) = if x.val % 2 = y.val % 2 then -1/((m:ℝ)-1) else 0 := by
    have hv : |lam x-lam y| ∈ Ω := by
      unfold Ω gapFrequencies
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨(x-y,y),Finset.mem_univ _,?_⟩,abs_pos.mpr (sub_ne_zero.mpr hz)⟩
      simp
    rw [← moment_abs, hPmom _ hv]
    by_cases h : 0 ≤ lam x-lam y
    · have hf : freq a (differenceWord x y) = |lam x-lam y| := by
        rw [abs_of_nonneg h]
        simpa [freq,a,zsmul_eq_mul] using differenceWord_sum lam x y
      have ht := label_eq_of_freq_eq a g hs (words |lam x-lam y|) (differenceWord x y) ((hwf _ hv).trans hf.symm)
      rw [target,ht]
      change (1-ε)*∑ j, q j * (ch (χ j) (∑ i,differenceWord x y i • g i)).re = _
      rw [differenceWord_sum]
      exact hphase x y hz
    · have hf : freq a (differenceWord y x) = |lam x-lam y| := by
        rw [abs_of_neg (lt_of_not_ge h),neg_sub]
        simpa [freq,a,zsmul_eq_mul] using differenceWord_sum lam y x
      have ht := label_eq_of_freq_eq a g hs (words |lam x-lam y|) (differenceWord y x) ((hwf _ hv).trans hf.symm)
      rw [target,ht]
      change (1-ε)*∑ j, q j * (ch (χ j) (∑ i,differenceWord y x i • g i)).re = _
      rw [differenceWord_sum,hphase y x (Ne.symm hz)]
      by_cases he : x.val%2=y.val%2
      · rw [if_pos he,if_pos he.symm]
      · rw [if_neg he,if_neg (Ne.symm he)]
  apply finiteUniform_corrected hn P Ω (moment P) 0
    (by rw [hPct]; norm_num) gapFrequencies_pos hPpos
    (by simp) (fun d _ q hq hz => gapFrequencies_cover d q hq hz)
  intro d hd
  unfold correlationTerms
  simp only [List.map_map,Function.comp_def,one_mul]
  have hsum : (Finset.univ.toList.map (fun x : ZMod (2*m) =>
      if lam (x+d)-lam x=0 then ct P else moment P |lam (x+d)-lam x|)).sum =
      ∑ x : ZMod (2*m), if lam (x+d)-lam x=0 then ct P else moment P |lam (x+d)-lam x| := by
    conv => rhs; rw [← Finset.univ.toList_toFinset,List.sum_toFinset _ Finset.univ.nodup_toList]
  rw [hsum]
  have ht (x : ZMod (2*m)) :
      (if lam (x+d)-lam x=0 then ct P else moment P |lam (x+d)-lam x|) =
        (if lam (x+d)=lam x then 1 else if (x+d).val%2=x.val%2 then -1/((m:ℝ)-1) else 0) := by
    by_cases hh : lam (x+d)=lam x
    · simp [hh,hPct]
    · rw [if_neg (sub_ne_zero.mpr hh),if_neg hh,moment_abs,hpair _ _ hh]
  simp_rw [ht]
  rw [parity_target_sum d hd]
  split_ifs
  · have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    field_simp [show (m:ℝ)-1 ≠ 0 by linarith]
    <;> ring
  · rfl

theorem finiteUniform_even_parity_order {N m : ℕ} [NeZero N]
    (hN : N=2*m) (hm : 2 ≤ m) (g : ZMod N → G)
    (hs : sound (fun x : ZMod N => lam x) g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0≤q j) (hqm : ∑ j,q j=1)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1)
    (hphase : ∀ x y : ZMod N, lam x ≠ lam y →
      (1-ε) * ∑ j, q j * (ch (χ j) (g x-g y)).re =
        if x.val%2=y.val%2 then -1/((m:ℝ)-1) else 0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / N := by
  subst N
  exact finiteUniform_even_parity hm g hs χ q hq hqm ε hε hε1 hphase

#print axioms finiteUniform_even_parity
#print axioms finiteUniform_even_parity_order
end CyclePilotEvenPhaseReadout
