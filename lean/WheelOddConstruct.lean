import WheelOddReference

noncomputable section
namespace WheelOddConstruct
open Finset Set MeasureTheory WheelPhaseLaw WheelMeasureLaw WheelOddLaw WheelHaar
variable {n : ℕ} [NeZero n]

/-- A finite negative-lag certificate on legal clock phases immediately
produces an exact physical law for every ordinary odd wheel n≥9.
Only a positive margin is needed, not a uniform lower bound in n. -/
theorem negative_margin_from_reference {J : Type} [Fintype J] (hn:3≤n)
    (href : (∫ z,readout z ∂(reference (n:=n)))=1)
    (B:ℝ) (hB:0≤B) (z:J→ClockPhase n) (w:J→ℝ)
    (hw:∀ j,0≤w j) (hm:∑ j,w j=1) (δ:ℝ) (hδ:0<δ)
    (hneg : ∑ j,w j • readout (z j) = -(δ • (1:Lags n))) :
    ∃ (K : Type) (_ : Fintype K) (t p : K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<p k) ∧ (∑ k,p k=1) ∧
      ∀ i j : WheelSpectrum.V n, (∑ k,p k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ)
        (t k) i j))=1/(n+1:ℝ) := by
  let a := 1/(1+δ)
  let b := δ/(1+δ)
  have hp : 0<1+δ := by linarith
  have ha : 0<a := div_pos one_pos hp
  have hb : 0<b := div_pos hδ hp
  have hab : b+a=1 := by dsimp [a,b]; field_simp; ring
  have hba : a*δ=b := by dsimp [a,b]; ring
  apply WheelCertificate.finite_certificate hn B hB z (fun j=>a*w j) b
    (fun j=>mul_nonneg ha.le (hw j)) hb
  · rw [← mul_sum,hm,mul_one,hab]
  · rw [href]
    simp_rw [mul_smul,← smul_sum,hneg,smul_neg,smul_smul,hba,add_neg_cancel]

theorem negative_margin {J : Type} [Fintype J] (hodd:Odd n) (hn:9≤n)
    (B:ℝ) (hB:0≤B) (z:J→ClockPhase n) (w:J→ℝ)
    (hw:∀ j,0≤w j) (hm:∑ j,w j=1) (δ:ℝ) (hδ:0<δ)
    (hneg : ∑ j,w j • readout (z j) = -(δ • (1:Lags n))) :
    ∃ (K : Type) (_ : Fintype K) (t p : K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<p k) ∧ (∑ k,p k=1) ∧
      ∀ i j : WheelSpectrum.V n, (∑ k,p k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ)
        (t k) i j))=1/(n+1:ℝ) :=
  negative_margin_from_reference (by omega) (WheelOddReference.reference_lags hodd hn) B hB z w hw hm δ hδ hneg

/-- Prescribed finite pair moments, with negative inequality stronger
than the exact target, create the requisite negative margin. -/
theorem odd_pair_negative {J:Type} [Fintype J] (hodd:Odd n)
    (z:J→ClockPhase n) (w:J→ℝ) (c:ℂ)
    (hzero₁ : ∀ j, j≠0 → ∑ k,(w k:ℂ)*coefficients (z k).val 0*starRingEnd ℂ (coefficients (z k).val j)=0)
    (hzero₂ : ∀ j, j≠0 → ∑ k,(w k:ℂ)*coefficients (z k).val j*starRingEnd ℂ (coefficients (z k).val 0)=0)
    (href : ∀ j, j≠0 → ∑ k,(w k:ℂ)*coefficients (z k).val (-j)*starRingEnd ℂ (coefficients (z k).val j)=1)
    (hother : ∀ i j, i≠0 → j≠0 → i≠j → i≠-j →
      ∑ k,(w k:ℂ)*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)=c) :
    ∀ d : {d:ZMod n // d≠0}, (∑ k,w k • readout (z k)) d=1+((n:ℂ)-3)*c := by
  intro d
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,Complex.real_smul,readout,lags,WheelFourier.corr,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc]
  exact WheelOddMoments.odd_punctured_moment_general hodd c _ hzero₁ hzero₂ href hother d.val d.property

#print axioms negative_margin_from_reference
#print axioms negative_margin
#print axioms odd_pair_negative
end WheelOddConstruct

