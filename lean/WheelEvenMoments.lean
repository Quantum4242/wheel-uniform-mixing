import WheelRootTag
import CyclePilotEvenGapCount

noncomputable section
namespace WheelEvenMoments
open Finset MeasureTheory WheelPhaseLaw WheelMeasureLaw WheelOddLaw WheelOddReference WheelHaar WheelSmall WheelLabelLaw
open CyclePilotCorrelation CyclePilotEvenGapCount CyclePilotCharacterWindow
variable {m : ℕ} [NeZero (2*m)]

/-- Existing full rim correlation count, with the two entries touching
zero removed. The deleted coordinate never supports an equal-gap pair
at a nonzero lag. This one identity handles every even rim order. -/
theorem punctured_parity (M : ZMod (2*m) → ZMod (2*m) → ℂ) (c e : ℝ)
    (hz₁ : ∀ j, j≠0 → M 0 j=0) (hz₂ : ∀ j, j≠0 → M j 0=0)
    (heq : ∀ i j, i≠0 → j≠0 → lam i=lam j → M i j=1)
    (hne : ∀ i j, i≠0 → j≠0 → lam i≠lam j → M i j=
      if i.val%2=j.val%2 then (c:ℂ) else (e:ℂ))
    (d : ZMod (2*m)) (hd:d≠0) :
    (∑ j, M (j+d) j) = if d.val%2=0 then (2:ℂ)+((2*m:ℕ)-4:ℝ)*c else ((2*m:ℕ)-2:ℝ)*e := by
  classical
  let a : ℝ := if d.val%2=0 then c else e
  let F : ZMod (2*m) → ℝ := fun j => if lam (j+d)=lam j then 1 else if d.val%2=0 then c else e
  have hne0 : lam d≠lam (0:ZMod (2*m)) := by
    intro h
    rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h <;> exact hd (by simpa using h)
  have hne1 : lam (0:ZMod (2*m))≠lam (-d) := by
    intro h
    rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h <;> exact hd (by simpa using h.symm)
  have hf (j : ZMod (2*m)) : M (j+d) j = (F j:ℂ) - (if j=0 then (a:ℂ) else 0) - (if j=-d then (a:ℂ) else 0) := by
    by_cases hj:j=0
    · subst j; simp [hz₂ d hd, F,a,hne0,hd]
    by_cases hk:j=-d
    · subst j; simp [hz₁ (-d) (neg_ne_zero.mpr hd),F,a,hne1,hd]
    have h0:j+d≠0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    by_cases h:lam (j+d)=lam j
    · simp [heq _ _ h0 hj h,F,h,hj,hk]
    · rw [hne _ _ h0 hj h]
      by_cases hh:d.val%2=0
      · simp [F,h,hj,hk,hh,(parity_preserved_iff j d).mpr hh]
      · have hh2 : (j+d).val%2 ≠ j.val%2 := fun he => hh ((parity_preserved_iff j d).mp he)
        simp [F,h,hj,hk,hh,hh2]
  simp_rw [hf,sum_sub_distrib]
  simp only [sum_ite_eq',sum_ite_eq,mem_univ,if_true]
  have hs : ∑ j,F j = if d.val%2=0 then 2+((2*m:ℕ)-2:ℝ)*c else (2*m:ℝ)*e := by
    by_cases he:d.val%2=0
    · simp only [F,he,if_true]
      have h := parity_target_sum d hd 1 c
      simp only [he,if_true,(parity_preserved_iff _ d).2 he] at h
      simpa using h
    · simp [F,he,equal_gaps_odd_shift d he,ZMod.card]
  rw [← Complex.ofReal_sum,hs]
  by_cases he:d.val%2=0 <;> simp [he,a] <;> ring

/-- Haar on the exact legal clock orbit: even lags have exactly two
reflected equal-energy pairs and odd lags none. -/
theorem reference_even (hn:5≤2*m) (hq:sound frequencies (qtag (n:=2*m))) :
    (∫ z,readout z ∂(reference (n:=2*m))) = fun d => if d.val.val%2=0 then 2 else 0 := by
  funext d
  let L : Lags (2*m) →L[ℝ] ℂ := ContinuousLinearMap.proj d
  change L (∫ z,readout z ∂(reference (n:=2*m)))=_
  rw [← L.integral_comp_comm (readout_integrable reference)]
  change (∫ z, ∑ j, coefficients z.val (j+d.val)*starRingEnd ℂ (coefficients z.val j) ∂reference)=_
  rw [integral_finsetSum _ (fun j _=>pair_integrable reference _ _)]
  have hEq (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i=lam j) : moments reference i j=1 := by
    rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h
    · subst i
      simp only [moments,coefficients,ite_eq_right hj,Complex.mul_conj,Circle.normSq_coe,integral_const,probReal_univ,one_smul,Complex.ofReal_one]
    · rw [h]; exact reference_reflected j hj
  have hNe (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i≠lam j) : moments reference i j=if i.val%2=j.val%2 then (0:ℂ) else 0 := by
    rw [ite_self]
    exact ref_raw hn i j hi hj (fun e=>h (congrArg lam e)) (fun e=>h ((CyclePilotOddGapCount.lam_eq_iff _ _).mpr (Or.inr e)))
  simpa [moments] using punctured_parity (moments reference) 0 0 (ref_zero_left hq) (ref_zero_right hq) hEq hNe d.val d.property

#print axioms punctured_parity
#print axioms reference_even
end WheelEvenMoments
