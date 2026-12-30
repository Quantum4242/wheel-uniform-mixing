import CyclePilotSimplex
import CyclePilotWindowConnect
import CyclePilotOddGapCount

/-! Odd-cycle synthesis from separating finite real simplex tags.
The checked normalized counting box provides the overlap; no character
orthogonality or phase orbit approximation is needed. -/
noncomputable section
namespace CyclePilotSimplexOdd
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotPolyLinear
  CyclePilotCharacterWindow CyclePilotWindowConnect CyclePilotWindowMass
  CyclePilotOddGapCount

variable {I F : Type*} [Fintype I] [Fintype F] [DecidableEq F] [AddCommGroup F]

omit [DecidableEq F] [AddCommGroup F] in
/-- Positive simplex/constant mixture for an odd n-cycle. -/
theorem simplex_margin (N : ℕ) (hn : 3 ≤ N)
    (hm : 1 < Fintype.card F) (hmn : Fintype.card F < N) :
    let m := CyclePilotSimplex.cardR F
    let ε := ((N : ℝ) - m) / ((N : ℝ)-1)
    0 < ε ∧ ε ≤ 1 ∧ (1-ε) * (-1/(m-1)) = -1/((N:ℝ)-1) := by
  have hN : (3 : ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
  have hmR : 1 < CyclePilotSimplex.cardR F := by
    unfold CyclePilotSimplex.cardR
    exact_mod_cast hm
  have hmnR : CyclePilotSimplex.cardR F < (N:ℝ) := by
    unfold CyclePilotSimplex.cardR
    exact_mod_cast hmn
  have hNpos : 0 < (N:ℝ)-1 := by linarith
  dsimp
  refine ⟨div_pos (sub_pos.mpr hmnR) hNpos, ?_, ?_⟩
  · apply (div_le_iff₀ hNpos).mpr
    linarith
  · have hmpos : 0 < CyclePilotSimplex.cardR F - 1 := by linarith
    field_simp
    ring

/-- A consistent finite-label map on actual raw-word frequencies,
nonzero on the chosen physical Bohr gaps, gives finite exact UAM on
an odd cycle whenever its label group has size strictly between 1 and N.
The gap words are provided explicitly; no separate overlap premise remains. -/
theorem finiteUniform_odd_simplex {N : ℕ} [NeZero N] (hn : 3 ≤ N) (hodd : Odd N)
    (a : I → ℝ) (g : I → F) (hs : sound a g)
    (hm : 1 < Fintype.card F) (hmn : Fintype.card F < N)
    (w : ℝ → I → ℤ)
    (hw : ∀ v ∈ gapFrequencies N, freq a (w v) = v)
    (hsep : ∀ v ∈ gapFrequencies N, tag g (w v) ≠ 0) :
    ∃ (T : List ℝ) (p : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ p t) ∧ (T.map p).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => p t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  classical
  let m := CyclePilotSimplex.cardR F
  let ε := ((N:ℝ)-m)/((N:ℝ)-1)
  let c := -1 / ((N:ℝ)-1)
  let Ω := gapFrequencies N
  let L := fun v => ((wordList a (w v)).length : ℝ)
  let B := 2 * ∑ v ∈ Ω, |c| * L v
  have hmar := simplex_margin (F := F) N hn hm hmn
  change 0 < ε ∧ ε ≤ 1 ∧ (1-ε) * (-1/(m-1)) = c at hmar
  obtain ⟨hε,hε1,hεc⟩ := hmar
  have hB : 0 ≤ B := by dsimp [B,L]; positivity
  obtain ⟨n, hn'⟩ := exists_nat_gt (B/ε)
  have hn0 : 0 < n := by
    exact_mod_cast lt_of_le_of_lt (div_nonneg hB hε.le) hn'
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hbudget : B/(n:ℝ) ≤ ε := by
    apply (div_le_iff₀ hnR).mpr
    have hh := (div_lt_iff₀ hε).mp hn'
    linarith
  obtain ⟨rep,hr⟩ := support_rep n a
  let A := generators a
  let S := boxSupport n A
  let b := amp n A
  let O := fun v => overlap n A v
  let D := CyclePilotSimplex.density S b (fun v => tag g (rep v))
  let P := [(ε,0)] ++ scale (1-ε) D
  have hDct : ct D = 1 := by
    unfold D
    rw [CyclePilotSimplex.density_ct hm]
    exact amp_mass n A hn0
  have hDmom (v : ℝ) (hv : v ∈ Ω) :
      moment D v = (-1/(m-1)) * O v := by
    have hh : moment D v =
        CyclePilotSimplex.kernel 0 (tag g (w v)) *
          ∑ u ∈ S, if u+v ∈ S then b u*b (u+v) else 0 := by
      unfold D
      apply CyclePilotSimplex.density_moment hm
      intro u hu huv
      have he : freq a (rep (u+v)) = freq a (rep u + w v) := by
        rw [hr _ huv, freq_add, hr _ hu, hw v hv]
      rw [label_eq_of_freq_eq a g hs _ _ he, tag_add]
    rw [CyclePilotSimplex.kernel_nonzero _ (hsep v hv), intersection_overlap] at hh
    exact hh
  have hPct : ct P = 1 := by
    unfold P
    rw [ct_append, ct_scale, hDct]
    simp [ct]
  have hPbase (t : ℝ) : ε ≤ eval P t := by
    unfold P
    rw [eval_append, eval_scale]
    have hh : 0 ≤ (1-ε)*eval D t :=
      mul_nonneg (sub_nonneg.mpr hε1) (CyclePilotSimplex.density_nonneg hm _ _ _ _)
    simp [eval] at hh ⊢
    linarith
  have hPmom (v : ℝ) (hv : v ∈ Ω) : moment P v = c * O v := by
    unfold P
    rw [moment_append, moment_scale, hDmom v hv]
    have hm0 : moment [(ε,0)] v = 0 := by
      rw [moment_formula]
      simp [ne_of_gt (gapFrequencies_pos v hv)]
    rw [hm0, zero_add, ← mul_assoc, hεc]
  have hres (v : ℝ) (hv : v ∈ Ω) :
      |c-moment P v| ≤ |c| * (L v/n) := by
    have ho := box_overlap n A (wordList a (w v)) hn0 (wordList_mem a (w v))
    rw [wordList_sum, hw v hv] at ho
    rw [hPmom v hv, show c-c*O v = c*(1-O v) by ring, abs_mul,
      abs_of_nonneg ho.1]
    exact mul_le_mul_of_nonneg_left ho.2 (abs_nonneg _)
  have hmargin : 2 * ∑ v ∈ Ω, |c-moment P v| ≤ ε := by
    calc
      _ ≤ 2 * ∑ v ∈ Ω, |c| * (L v/n) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum hres
      _ = B/n := by
        simp_rw [← mul_div_assoc]
        rw [← sum_div, mul_div_assoc]
      _ ≤ ε := hbudget
  exact finiteUniform_odd_constant hn hodd P ε hPct hPbase hmargin

#print axioms simplex_margin
#print axioms finiteUniform_odd_simplex
end CyclePilotSimplexOdd
