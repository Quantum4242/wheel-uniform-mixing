import WheelDyadicNonsquare
import WheelSquareTag
import CyclePilotFullRoot

noncomputable section
namespace WheelSquareEvenTag
open scoped BigOperators
open Finset WheelSquareTag WheelPhaseLaw WheelCycleLift CyclePilotCharacterWindow CyclePilotProjection CyclePilotCorrelation CyclePilotAxis
variable {n:ℕ} [NeZero n]

private theorem axis_not_zero (i:PrimeAxis n) : (primePowerLower i:ZMod (primePowerLower i*i.val))≠0 := by
  have hp : 2 ≤ i.val := (primeAxis_prime i).two_le
  have hq:0<primePowerLower i := pow_pos (primeAxis_prime i).pos _
  intro h
  have he:=congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by nlinarith : primePowerLower i<primePowerLower i*i.val),ZMod.val_zero] at he
  omega

theorem root_zero : rootMask (0:ZMod n)=1 := by
  unfold rootMask tensorMask
  apply prod_eq_one
  intro i _
  change axisMask ((ZMod.castHom (primePowerAxis_dvd i) _) 0)=1
  rw [map_zero]
  simp [axisMask,Ne.symm (axis_not_zero i)]

private theorem support {p q:ℕ} (x:ZMod (q*p)) (h:axisMask x≠0) : x=0∨x=(q:ZMod (q*p)) := by
  by_contra hh
  push_neg at hh
  exact h (by simp [axisMask,hh.1,hh.2])

/-- With even rim order the overlap is no longer just the origin:
it is contained in the two-torsion subgroup. -/
theorem overlap_self (j:ZMod n) (h:rootMask j≠0) (h':rootMask (-j)≠0) : j= -j := by
  apply primePowerCoordinates_bijective.injective
  funext i
  have hi : axisMask (primePowerCoordinates j i)≠0 := by
    intro hz; exact h (prod_eq_zero (mem_univ i) hz)
  have hi' : axisMask (primePowerCoordinates (-j) i)≠0 := by
    intro hz; exact h' (prod_eq_zero (mem_univ i) hz)
  have he : primePowerCoordinates (-j) i= -primePowerCoordinates j i := map_neg _ _
  rw [he] at hi'
  rw [he]
  rcases support _ hi with hh|hh
  · simp [hh]
  · rcases support _ hi' with hk|hk
    · rw [hk,neg_eq_zero.mp hk]
    · rw [hh] at hk ⊢; exact hk.symm

theorem d_zero : dLabel (0:ZMod n)=2 := by simp [dLabel,root_zero]

theorem d_bound_two (j:ZMod n) : |dLabel j|≤2 := by
  unfold dLabel
  exact (abs_add_le _ _).trans (by linarith [rootMask_abs j,rootMask_abs (-j)])

theorem d_bound_one (j:ZMod n) (h:j≠ -j) : |dLabel j|≤1 := by
  by_cases hz:rootMask j=0
  · simpa [dLabel,hz] using rootMask_abs (-j)
  · have hz':rootMask (-j)=0 := by by_contra hh; exact h (overlap_self j hz hh)
    simpa [dLabel,hz'] using rootMask_abs j

/-- Any two nonzero self-opposite indices coincide. Consequently
a pair of distinct nonconstant phases has harmonic difference ≤3. -/
theorem self_unique (i j:ZMod n) (hi:i≠0) (hj:j≠0) (h1:i= -i) (h2:j= -j) : i=j := by
  have hn:=NeZero.pos n
  have hval (x:ZMod n) (hx:x≠0) (he:x= -x) : 2*x.val=n := by
    have h:=congrArg ZMod.val he
    rw [CyclePilotPrimePowerPhysical.val_neg_reflect] at h
    have hz:x.val≠0 := fun h=>hx ((ZMod.val_eq_zero x).mp h)
    simp [CyclePilotReduction.reflectExponent,hz] at h
    have hv:=ZMod.val_lt x
    omega
  apply ZMod.val_injective
  have h3:=hval i hi h1; have h4:=hval j hj h2
  omega

theorem d_gap_bound (i j:ZMod n) (hi:i≠0) (hj:j≠0) : |dLabel i-dLabel j|≤3 := by
  by_cases he:i=j
  · simp [he]
  by_cases hs:i= -i
  · have hjs:j≠ -j := fun h=>he (self_unique i j hi hj hs h)
    exact (abs_sub _ _).trans (by linarith [d_bound_two i,d_bound_one j hjs])
  · exact (abs_sub _ _).trans (by linarith [d_bound_one i hs,d_bound_two j])

theorem d_one_gap (j:ZMod n) : |dLabel j-1|≤3 := (abs_sub _ _).trans (by linarith [d_bound_two j,show |(1:ℤ)|=1 by norm_num])

/-- Full-root word preservation makes the integer readout sound for all
orders, even with zero eigenvalue (no extra zero case needed). -/
theorem d_sound (hn:1<n) : sound lam (dLabel (n:=n)) := by
  intro w hw
  have hc : ∑ j,(w j:ℂ)*CyclePilotFourier.eigenvalue j=0 := by simp_rw [eigenvalue_real]; unfold freq at hw; exact_mod_cast hw
  have hroot : fourier (w+reversal w) 1=0 := real_root_word w (by simpa [CyclePilotFourier.eigenvalue,chi] using hc)
  have hh := full_root_relation_preserved hn (w+reversal w) (rootMask (n:=n)) (by simpa [fourier] using hroot) rootMask_fibre
  change pair (w+reversal w) rootMask=0 at hh
  rw [pair_add,pair_reversal] at hh
  unfold pair at hh
  unfold tag dLabel
  simp_rw [smul_add,sum_add_distrib]
  exact hh

theorem square_integer (hn:1<n) (s:ℤ) (hs:q n=(s:ℝ)) :
    sound frequencies (squareTag (dLabel (n:=n)) (1:ℤ) s) :=
  squareTag_sound _ _ s hs (by rw [d_zero]; norm_num) (by intro x y h; change (2:ℤ)*x=2*y at h; omega) (d_sound hn)

#print axioms d_gap_bound
#print axioms d_sound
#print axioms square_integer
end WheelSquareEvenTag
