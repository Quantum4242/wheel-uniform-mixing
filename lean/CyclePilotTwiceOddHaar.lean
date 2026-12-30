import CyclePilotTwiceOddCoordinates
import CyclePilotGeneralReadout
import CyclePilotPrimePowerPhysical

noncomputable section
namespace CyclePilotTwiceOddHaar
open scoped BigOperators
open Finset CyclePilotTwiceOddCoordinates CyclePilotDoubleOddSpectrum
open CyclePilotOddGapCount CyclePilotCorrelation CyclePilotCosineAlgebra
open CyclePilotGeneralReadout
variable {m : ℕ} [NeZero m] [NeZero (2*m)]

/-- Opposite odd-cycle eigenvalues would identify a positive and negative
parity row in the doubled spectrum, contrary to exact reflection equality. -/
theorem odd_lam_add_ne_zero (hm : Odd m) (i j : ZMod m) : lam i+lam j≠0 := by
  intro hz
  let e := coord hm
  let x := e.symm (0,i)
  let y := e.symm (1,j)
  have hx : (row hm x,oddPart x)=(0,i) := by
    change e x=_
    exact e.apply_symm_apply _
  have hy : (row hm y,oddPart y)=(1,j) := by
    change e y=_
    exact e.apply_symm_apply _
  have hx0 : row hm x=0 := congrArg Prod.fst hx
  have hy1 : row hm y=1 := congrArg Prod.fst hy
  have hxi : oddPart x=i := congrArg Prod.snd hx
  have hyj : oddPart y=j := congrArg Prod.snd hy
  have he : x.val%2=0 := by rw [← row_val hm,hx0]; rfl
  have ho : y.val%2≠0 := by rw [← row_val hm,hy1]; decide
  have hh : lam x=lam y := by
    rw [lam_signed hm x,lam_signed hm y,hxi,hyj]
    simp [paritySign,he,ho]
    linarith
  rcases (lam_eq_iff _ _).1 hh with h|h
  · rw [h,hy1] at hx0
    exact (by decide : (1:ZMod 2)≠0) hx0
  · have hn : row hm (-y)=-row hm y := by simp [row]
    rw [h,hn,hy1] at hx0
    exact (by decide : -(1:ZMod 2)≠0) hx0

/-- Finite, exact Haar values of any explicitly supplied finite set of
physical cosine frequencies. This is an actual finite positive real time law. -/
theorem finite_cos_haar {I : Type} [Fintype I] (ω : I→ℝ) :
    SamplingLaw (fun i t=>Real.cos (ω i*t)) (fun i=>if ω i=0 then 1 else 0) := by
  classical
  have h := finitePoly (ι:=I) [(1,0)] (fun i=>[(1,ω i)])
    (fun i=>if ω i=0 then 1 else 0) (by norm_num [ct])
    (fun t _=>by norm_num [eval]) (by
      intro i
      by_cases hi:ω i=0 <;> norm_num [product,pair,ct,hi])
  have he : (fun i t => eval [(1,ω i)] t) = fun i t => Real.cos (ω i*t) := by
    funext i t
    simp [eval]
  rwa [he] at h

#print axioms odd_lam_add_ne_zero
#print axioms finite_cos_haar
end CyclePilotTwiceOddHaar
