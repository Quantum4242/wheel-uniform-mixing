import WheelEvenSeedLaw
noncomputable section
namespace WheelSquareEvenReference
open Finset MeasureTheory WheelEvenMoments WheelPhaseLaw WheelMeasureLaw WheelOddLaw WheelOddReference WheelHaar WheelSmall WheelLabelLaw WheelOddFamilies
open CyclePilotCorrelation CyclePilotEvenGapCount CyclePilotCharacterWindow
variable {m:ℕ} [NeZero (2*m)]
theorem reference_square (hn:9≤2*m) :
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
    exact ref_raw (by omega) i j hi hj (fun e=>h (congrArg lam e)) (fun e=>h ((CyclePilotOddGapCount.lam_eq_iff _ _).mpr (Or.inr e)))
  simpa [moments] using punctured_parity (moments reference) 0 0 (reference_zero_left hn) (reference_zero_right hn) hEq hNe d.val d.property


theorem negative_square {A:Type} [Fintype A] (hn:9≤2*m) (B:ℝ) (hB:0≤B)
    (z:A→ClockPhase (2*m)) (v:A→ℝ) (hv:∀ k,0≤v k) (hv1:∑ k,v k=1)
    (δ:ℝ) (hδ:0<δ)
    (hmean:∀ d:{d:ZMod (2*m)//d≠0},(∑ k,v k • readout (z k)) d=if d.val.val%2=0 then -(δ:ℂ) else 0) : lateLaw (2*m) B := by
  let a : ℝ := 2/(2+δ)
  let b : ℝ := δ/(2+δ)
  have ha:0<a := by dsimp [a]; positivity
  have hb:0<b := by dsimp [b]; positivity
  have hab:b+a=1 := by dsimp [a,b]; field_simp; ring
  apply WheelCertificate.finite_certificate (by omega) B hB z (fun k=>a*v k) b (fun k=>mul_nonneg ha.le (hv k)) hb
  · rw [← mul_sum,hv1,mul_one,hab]
  · rw [reference_square hn]
    simp_rw [mul_smul,← smul_sum]
    funext d
    simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,hmean]
    by_cases hp:d.val.val%2=0 <;> simp [hp,a,b,Complex.ofReal_div,Complex.ofReal_add] <;> field_simp <;> ring


#print axioms reference_square
#print axioms negative_square
end WheelSquareEvenReference
