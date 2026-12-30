import CyclePilotEvenGapCount
import CyclePilotPhaseSynthesis

/-! A reusable physical pair-target readout for any cycle order N ≥ 3. -/
noncomputable section
namespace CyclePilotGeneralPairPhaseReadout
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotPrimePowerPhysical CyclePilotEvenGapCount
open CyclePilotCharacterWindow CyclePilotPhaseSynthesis CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotMomentInterface

variable {N : ℕ} [NeZero N]
variable {G J : Type*} [AddCommGroup G] [Fintype J]

theorem finiteUniform_pair_target (hn : 3 ≤ N) (g : ZMod N → G)
    (hs : sound (fun x : ZMod N => lam x) g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0≤q j) (hqm : ∑ j,q j=1)
    (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1)
    (targetPair : ZMod N → ZMod N → ℝ)
    (hsym : ∀ x y, targetPair x y=targetPair y x)
    (hphase : ∀ x y : ZMod N, lam x ≠ lam y →
      (1-ε) * ∑ j, q j * (ch (χ j) (g x-g y)).re = targetPair x y)
    (hcor : ∀ d : ZMod N, d≠0 →
      (∑ x : ZMod N, if lam (x+d)=lam x then 1 else targetPair (x+d) x) = 0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (N : ℕ) := by
  classical
  let a : ZMod N → ℝ := lam
  let Ω := gapFrequencies N
  have hwords : ∀ v ∈ Ω, ∃ w : ZMod N → ℤ, freq a w = v := by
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
  let words : ℝ → ZMod N → ℤ := fun v => if hv : v∈Ω then w v hv else 0
  have hwf (v : ℝ) (hv : v ∈ Ω) : freq a (words v) = v := by simpa [words,hv] using hw v hv
  obtain ⟨P,hPct,hPpos,hPmom⟩ :=
    positive_phase_density a g hs χ q hq hqm ε hε hε1 Ω words gapFrequencies_pos hwf
  have hpair (x y : ZMod N) (hz : lam x ≠ lam y) :
      moment P (lam x-lam y) = targetPair x y := by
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
      exact hsym y x
  apply finiteUniform_corrected hn P Ω (moment P) 0
    (by rw [hPct]; norm_num) gapFrequencies_pos hPpos
    (by simp) (fun d _ q hq hz => gapFrequencies_cover d q hq hz)
  intro d hd
  unfold correlationTerms
  simp only [List.map_map,Function.comp_def,one_mul]
  have hsum : (Finset.univ.toList.map (fun x : ZMod N =>
      if lam (x+d)-lam x=0 then ct P else moment P |lam (x+d)-lam x|)).sum =
      ∑ x : ZMod N, if lam (x+d)-lam x=0 then ct P else moment P |lam (x+d)-lam x| := by
    conv => rhs; rw [← Finset.univ.toList_toFinset,List.sum_toFinset _ Finset.univ.nodup_toList]
  rw [hsum]
  have ht (x : ZMod N) :
      (if lam (x+d)-lam x=0 then ct P else moment P |lam (x+d)-lam x|) =
        (if lam (x+d)=lam x then 1 else targetPair (x+d) x) := by
    by_cases hh : lam (x+d)=lam x
    · simp [hh,hPct]
    · rw [if_neg (sub_ne_zero.mpr hh),if_neg hh,moment_abs,hpair _ _ hh]
  simp_rw [ht]
  exact hcor d hd

#print axioms finiteUniform_pair_target
end CyclePilotGeneralPairPhaseReadout
