import WheelSquareCompensate

noncomputable section
namespace WheelSquareAtom
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelOddReference
open CyclePilotCorrelation CyclePilotCharacterWindow CyclePilotPhaseCriterion WheelLabelLaw WheelCycleLift WheelSquareTag
variable {n:ℕ} [NeZero n]
variable {F:Type} [AddCommGroup F]

def shiftedAtom (g:I n→F) (D:I n→ℤ) (χ:AddChar F Circle) (u:Circle) : I n→Circle :=
  fun i=>χ (g i)*u^D i

/-- Any pointwise product of a group character and an integer shift
character is legal whenever both labels preserve spectral relations. -/
theorem atom_legal (g:I n→F) (D:I n→ℤ) (χ:AddChar F Circle) (u:Circle)
    (hg:sound frequencies g) (hD:sound frequencies D) :
    legal frequencies (shiftedAtom g D χ u) := by
  intro w hw
  have h1 := hg w hw
  have h2 := hD w hw
  simp only [shiftedAtom,mul_zpow,prod_mul_distrib,← AddChar.map_zsmul_eq_zpow,← zpow_mul]
  have hc (S:Finset (I n)) : ∏ i∈S,χ (w i • g i)=χ (∑ i∈S,w i • g i) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp [hi,ih,map_add_eq_mul]
  have hz (S:Finset (I n)) : ∏ i∈S,u^(D i*w i)=u^(∑ i∈S,D i*w i) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp [hi,ih,zpow_add]
  rw [hc,hz]
  have h2' : ∑ i,D i*w i=0 := by simpa [tag,zsmul_eq_mul,mul_comm] using h2
  rw [show ∑ i,w i • g i=0 from h1,h2']
  simp

def squareAtom (f:ZMod n→F) (a:F) (s:ℤ) (χ:AddChar F Circle) (u:Circle) : I n→Circle :=
  shiftedAtom (squareTag f a s) (squareTag (dLabel (n:=n)) (1:ℤ) s) χ u

/-- The common shift establishes the physical hub clock, without
pretending it is independent of the remaining spectrum. -/
theorem squareAtom_clock (f:ZMod n→F) (a:F) (s:ℤ) (χ:AddChar F Circle) (u:Circle)
    (hclock:(χ a*u)^s∈clockSet) :
    squareAtom f a s χ u (.inl ())∈clockSet := by
  change χ (squareTag f a s (.inl ()))*u^(squareTag dLabel (1:ℤ) s (.inl ())) ∈ clockSet
  simp only [squareTag,liftTag,qtag,zero_add,mul_one,zsmul_eq_mul,mul_one,map_zsmul_eq_zpow] at *
  simpa [mul_zpow] using hclock

def legalSquareAtom (ho:Odd n) (hn:1<n) (f:ZMod n→F) (a:F) (s:ℤ)
    (hs:q n=(s:ℝ)) (ha:(2:ℤ) • a=f 0)
    (hd:Function.Injective (fun x:F=>(2:ℤ) • x)) (hf:sound lam f)
    (χ:AddChar F Circle) (u:Circle) (hclock:(χ a*u)^s∈clockSet) : ClockPhase n :=
  ⟨squareAtom f a s χ u,
    atom_legal _ _ _ _ (squareTag_sound f a s hs ha hd hf) (square_integer_tag ho hn s hs),
    squareAtom_clock f a s χ u hclock⟩

theorem squareAtom_nonzero (f:ZMod n→F) (a:F) (s:ℤ) (χ:AddChar F Circle) (u:Circle)
    (j:ZMod n) (hj:j≠0) :
    coefficients (squareAtom f a s χ u) j=(χ (f j):ℂ)*(u:ℂ)^dLabel j := by
  simp [coefficients,squareAtom,shiftedAtom,squareTag,liftTag,qtag,hj,Circle.coe_zpow]

theorem squareAtom_plus (f:ZMod n→F) (a:F) (s:ℤ) (χ:AddChar F Circle) (u:Circle) :
    squareAtom f a s χ u (p n)=(χ a*u)^(1+s) := by
  simp only [squareAtom,shiftedAtom,squareTag,liftTag,p,qtag,mul_one,zsmul_eq_mul]
  have he : a+s • a=(1+s) • a := by rw [add_zsmul,one_zsmul]
  rw [he,map_zsmul_eq_zpow,mul_zpow]
  simp

theorem squareAtom_minus (f:ZMod n→F) (a:F) (s:ℤ) (χ:AddChar F Circle) (u:Circle) :
    squareAtom f a s χ u (r (0:ZMod n))=(χ a*u)^(1-s) := by
  simp only [squareAtom,shiftedAtom,squareTag,liftTag,r,qtag,ite_true,mul_neg,mul_one,zsmul_eq_mul]
  have he : a+(-s) • a=(1-s) • a := by rw [sub_eq_add_neg,add_zsmul,one_zsmul]
  rw [he,map_zsmul_eq_zpow,mul_zpow]
  congr 1

theorem squareAtom_zero (f:ZMod n→F) (a:F) (s:ℤ) (hs:q n=(s:ℝ))
    (χ:AddChar F Circle) (u:Circle) (hclock:(χ a*u)^s∈clockSet) :
    coefficients (squareAtom f a s χ u) 0 = ((χ a*u:Circle):ℂ)^(1+s)/((s:ℤ):ℂ) := by
  let v := χ a*u
  have hh : (v^s)^2=(-1:Circle) := (WheelHaar.clock_sq _).mp hclock
  have hh' : v^(1-s)= -v^(1+s) := by
    have hprod : v^(1-s)*(v^s)^2 = v^(1+s) := by
      rw [sq,← zpow_add,← zpow_add]
      congr 1; ring
    rw [hh,mul_neg_one] at hprod
    exact neg_eq_iff_eq_neg.mp hprod
  have hs0 : (s:ℂ)≠0 := by
    have hq : 0<q n := Real.sqrt_pos.2 (by positivity)
    rw [hs] at hq
    exact_mod_cast hq.ne'
  rw [coefficients,if_pos rfl,squareAtom_plus,squareAtom_minus]
  change ((((q n:ℝ):ℂ)+1)*(v^(1+s):Circle).val+
    (((q n:ℝ):ℂ)-1)*(v^(1-s):Circle).val)/(2*((q n:ℝ):ℂ))= (v:ℂ)^(1+s)/(s:ℂ)
  rw [hh',Circle.coe_neg,Circle.coe_zpow,hs]
  push_cast
  field_simp
  ring

#print axioms atom_legal
#print axioms squareAtom_clock
#print axioms legalSquareAtom
#print axioms squareAtom_nonzero
#print axioms squareAtom_zero
end WheelSquareAtom

