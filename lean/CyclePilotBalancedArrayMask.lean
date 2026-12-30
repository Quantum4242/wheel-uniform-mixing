import CyclePilotRatioResidue
noncomputable section
namespace CyclePilotBalancedArrayMask
open Finset CyclePilotPrimeIntroCRT CyclePilotRatioResidue CyclePilotWeightedReflection
variable {m q : ℕ} [NeZero m] [Fact q.Prime]
theorem array_exists (hm : Odd m) (hq : 11≤q) :
    ∃ f : ZMod m→ZMod q→ZMod q,
      (∀ i b,f (-i) (-b)=f i b) ∧ (∀ b,Harmonic (fun i=>f i b)) ∧
      (∀ i,∑ b,f i b=0) ∧ (∀ i,i≠0→Function.Injective (f i)) ∧
      (∀ b c,f 0 b=f 0 c ↔ b=c ∨ b= -c) := by
  classical
  have hchar : ringChar (ZMod q)≠2 := by rw [ringChar.eq (ZMod q) q]; omega
  obtain ⟨P,r,hr0,hr1,hrn,hP,hP0,hPs,hPair,hW,hWi⟩ :=
    exists_weighted (K:=ZMod q) hchar (by simpa using hq)
  obtain ⟨A,hA,hAn,hAr⟩ := actual_ratio_mask hm r hr0 hr1 hrn
  let f (i : ZMod m) (b : ZMod q) := A i*P b + A (-i)*P (-b)
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro i b
    simp [f,add_comm]
  · intro b p hp hd x
    dsimp [f]
    rw [sum_add_distrib,← sum_mul,←sum_mul,hA p hp hd x]
    have he := harmonic_affine_neg A hA 0 p hp hd x
    simp only [zero_sub] at he
    rw [he,zero_mul,zero_mul,add_zero]
  · intro i
    dsimp [f]
    rw [sum_add_distrib,←mul_sum,←mul_sum,hPs]
    have he : (∑ b:ZMod q,P (-b))=∑ b,P b := Equiv.sum_comp (Equiv.neg (ZMod q)) P
    rw [he,hPs,mul_zero,mul_zero,add_zero]
  · intro i hi x y he
    change A i*P x + A (-i)*P (-x)=A i*P y+A (-i)*P (-y) at he
    rcases hAr i hi with hs|hs
    · apply hW.1
      apply mul_left_cancel₀ (hAn i)
      change A i*(P x+r*P (-x))=A i*(P y+r*P (-y))
      rw [hs] at he
      linear_combination he
    · apply hWi.1
      apply mul_left_cancel₀ (hAn i)
      change A i*(P x+r⁻¹*P (-x))=A i*(P y+r⁻¹*P (-y))
      rw [hs] at he
      linear_combination he
  · intro b c
    change A 0*P b+A (-0)*P (-b)=A 0*P c+A (-0)*P (-c) ↔ b=c ∨ b= -c
    rw [neg_zero,←mul_add,←mul_add]
    constructor
    · intro he; exact (hPair b c).mp (mul_left_cancel₀ (hAn 0) he)
    · intro he; rw [(hPair b c).mpr he]


#print axioms array_exists
end CyclePilotBalancedArrayMask
