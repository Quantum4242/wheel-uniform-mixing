import WheelSquareEvenLaw
import WheelSquareEvenReference
import WheelEvenSectorMoments

noncomputable section
namespace WheelSquareEvenAssembly
open scoped BigOperators
open Finset WheelPhaseLaw WheelMeasureLaw WheelOddFamilies WheelSquareCompensate WheelSquareEvenReference WheelEvenSectorMoments CyclePilotCorrelation
set_option maxHeartbeats 1000000

/-- A normalized finite law with the two sector moments has the strict
negative even-lag margin required for a physical square-clock wheel.
This handles all rim sizes at once once the phase moments are supplied. -/
theorem from_moments {m:ℕ} [NeZero (2*m)] {J:Type} [Fintype J]
    (hn:9≤2*m) (a:ZMod (2*m)) (ha:a≠0) (han:a≠ -a) (hap:a.val%2=(-a).val%2) (he:a.val%2=0)
    (B:ℝ) (hB:0≤B) (z:J→ClockPhase (2*m)) (w:J→ℝ)
    (hw:∀ k,0≤w k) (hw1:∑ k,w k=1)
    (c d:ℝ) (hneg:2+((2*m:ℕ)-4:ℝ)*c<0) (hodd:4*c+((2*m:ℕ)-6:ℝ)*d=0)
    (hzero:∀ j,j≠0→finiteMoment z w 0 j=0)
    (heq:∀ i j,i≠0→j≠0→lam i=lam j→finiteMoment z w i j=1)
    (hsame:∀ i j,i≠0→j≠0→lam i≠lam j→i.val%2=j.val%2→finiteMoment z w i j=(c:ℂ))
    (hcross:∀ i j,i≠0→j≠0→i.val%2≠j.val%2→finiteMoment z w i j=if i=a∨i= -a∨j=a∨j= -a then (c:ℂ) else d) :
    lateLaw (2*m) B := by
  classical
  have hzero' (j:ZMod (2*m)) (hj:j≠0) : finiteMoment z w j 0=0 := by
    have h := congrArg (starRingEnd ℂ) (hzero j hj)
    unfold finiteMoment at h ⊢
    simp only [map_sum,map_mul,map_zero,Complex.conj_ofReal,Complex.conj_conj] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  apply negative_square hn B hB z w hw hw1 (-(2+((2*m:ℕ)-4:ℝ)*c)) (by linarith)
  intro l
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,Complex.real_smul,readout,lags,WheelFourier.corr,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc]
  change (∑ j,finiteMoment z w (j+l.val) j)=_
  by_cases hl:l.val.val%2=0
  · rw [even_lag _ c heq hsame l.val l.property hl,if_pos hl,hzero' _ l.property,
      hzero _ (neg_ne_zero.mpr l.property)]
    push_cast
    ring
  · rw [odd_lag _ (c:ℂ) (d:ℂ) a ha han hap hcross l.val l.property hl,if_neg hl,
       hzero' _ l.property,hzero _ (neg_ne_zero.mpr l.property)]
    have hno:¬(l.val=a∨l.val= -a) := by
      rintro (h|h) <;> apply hl <;> rw [h] <;> simp [he,← hap]
    rw [if_neg hno,add_zero,add_zero]
    exact_mod_cast hodd

#print axioms from_moments
end WheelSquareEvenAssembly
