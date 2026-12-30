import CyclePilotTwiceOddPhase

/-! A strict negative ordinary row margin with zero anomalous rows
gives exact physical twice-odd uniform mixing, without new density
or time-attainment hypotheses. -/
noncomputable section
namespace CyclePilotTwiceOddMarginUAM
open scoped BigOperators
open Finset CyclePilotTwiceOddPhase CyclePilotTwiceOddCoordinates
open CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotHaarReadout
open CyclePilotDoubleOddSpectrum CyclePilotOddGapCount CyclePilotEvenGapCount
open CyclePilotCorrelation CyclePilotPrimePowerPhysical CyclePilotGeneralPairPhaseReadout
variable {m : ℕ} [NeZero m] [NeZero (2*m)] {J : Type} [Fintype J]

def pairMoment (z : J→ZMod m→Circle) (q : J→ℝ) (x y : ZMod (2*m)) : ℝ :=
  ∑ j,q j*dPair (signedAtom (z j) x) (signedAtom (z j) y)

theorem pairMoment_sym (z : J→ZMod m→Circle) (q : J→ℝ) (x y : ZMod (2*m)) :
    pairMoment z q x y=pairMoment z q y x := by
  unfold pairMoment
  apply sum_congr rfl
  intro j hj
  rw [dPair_sym]

theorem equal_label_of_equal_lam {G : Type*} [AddCommGroup G] (g : ZMod (2*m)→G)
    (hs : sound lam g) (x y : ZMod (2*m)) (h : lam x=lam y) : g x=g y := by
  have hf : freq lam (differenceWord x y)=0 := by
    simp only [freq,← zsmul_eq_mul]
    rw [differenceWord_sum,h,sub_self]
  have ht := hs (differenceWord x y) hf
  unfold tag at ht
  rw [differenceWord_sum] at ht
  exact sub_eq_zero.mp ht

theorem pairMoment_equal (hm : Odd m) (z : J→ZMod m→Circle) (hz : ∀ j,legal lam (z j))
    (q : J→ℝ) (hqm : ∑ j,q j=1) (x y : ZMod (2*m)) (h : lam x=lam y) :
    pairMoment z q x y=1 := by
  have hg := equal_label_of_equal_lam (signedLabel z) (signedLabelSound hm z hz) x y h
  unfold pairMoment
  have hzero (j : J) : (ch (evalChar j) 0).re=1 := by simp [ch,evalChar]
  simp_rw [← char_pair,hg,sub_self,hzero,mul_one]
  exact hqm

theorem pairMoment_row (hm : Odd m) (z : J→ZMod m→Circle) (q : J→ℝ) (δ : ℝ)
    (hD : ∀ h : ZMod m, h≠0 → ∑ j,q j*diffRow (z j) h = -δ)
    (hS : ∀ h : ZMod m, ∑ j,q j*sumRow (z j) h=0)
    (d : ZMod (2*m)) (hd : d≠0) :
    ∑ x : ZMod (2*m), pairMoment z q (x+d) x =
      if d.val%2=0 then -2*δ else 0 := by
  unfold pairMoment
  rw [sum_comm]
  simp_rw [← mul_sum,signedRow _ hm]
  by_cases he : d.val%2=0
  · simp only [he,ite_true]
    simp_rw [show ∀ (j : J), q j*(2*diffRow (z j) (oddPart d)) = 2*(q j*diffRow (z j) (oddPart d)) by intro; ring]
    rw [← mul_sum,hD _ (oddPart_nonzero_of_even hm d hd he)]
    ring
  · simp only [he,ite_false]
    simp_rw [show ∀ (j : J), q j*(2*sumRow (z j) (oddPart d)) = 2*(q j*sumRow (z j) (oddPart d)) by intro; ring]
    rw [← mul_sum,hS,mul_zero]

theorem finiteUniform_of_negative_margin (hm3 : 3≤m) (hm : Odd m)
    (z : J→ZMod m→Circle) (hz : ∀ j,legal lam (z j))
    (q : J→ℝ) (hq : ∀j,0≤q j) (hqm : ∑ j,q j=1) (δ : ℝ) (hδ : 0<δ)
    (hD : ∀ h : ZMod m, h≠0 → ∑ j,q j*diffRow (z j) h = -δ)
    (hS : ∀ h : ZMod m, ∑ j,q j*sumRow (z j) h=0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (2*m),
        (T.map (fun t => w t * Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/(2*m:ℕ) := by
  classical
  let ε := δ/(1+δ)
  have hε : 0<ε := div_pos hδ (by linarith)
  have hε1 : ε≤1 := (div_le_one (by linarith : 0<1+δ)).2 (by linarith)
  let tp (x y : ZMod (2*m)) := (1-ε)*pairMoment z q x y
  apply finiteUniform_pair_target (by omega) (signedLabel z) (signedLabelSound hm z hz)
    evalChar q hq hqm ε hε hε1 tp
  · intro x y
    simp only [tp,pairMoment_sym z q x y]
  · intro x y hxy
    dsimp only [tp,pairMoment]
    simp_rw [char_pair]
  · intro d hd
    have ht (x : ZMod (2*m)) :
        (if lam (x+d)=lam x then 1 else tp (x+d) x) =
        (1-ε)*pairMoment z q (x+d) x + (if lam (x+d)=lam x then ε else 0) := by
      by_cases he:lam (x+d)=lam x
      · rw [if_pos he,if_pos he,pairMoment_equal hm z hz q hqm _ _ he]
        ring
      · simp [he,tp]
    simp_rw [ht]
    rw [sum_add_distrib,← mul_sum,pairMoment_row hm z q δ hD hS d hd]
    have hc := parity_target_sum d hd ε 0
    simp only [ite_self,mul_zero,add_zero] at hc
    rw [hc]
    by_cases he:d.val%2=0
    · simp only [he,ite_true]
      dsimp [ε]
      field_simp
      <;> ring
    · simp [he]

#print axioms equal_label_of_equal_lam
#print axioms pairMoment_equal
#print axioms pairMoment_row
#print axioms finiteUniform_of_negative_margin
end CyclePilotTwiceOddMarginUAM
