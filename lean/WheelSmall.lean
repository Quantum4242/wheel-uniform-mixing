import WheelOddSeeds

noncomputable section
namespace WheelSmall
open scoped BigOperators
open Finset MeasureTheory Set WheelPhaseLaw WheelMeasureLaw WheelOddLaw WheelOddReference WheelHaar
open CyclePilotCorrelation CyclePilotCharacterWindow CyclePilotPhaseCriterion WheelLabelLaw WheelCycleLift
open CyclePilotProjection CyclePilotAxis WheelOddFamilies
variable {n:ℕ} [NeZero n]

/-- The clock's independent half-turn, constructed directly from its
integer tag, gives a group element killing every hub/rim cross moment. -/
def clockFlip (hq:sound frequencies (qtag (n:=n))) : G (n:=n) :=
  ⟨fun i=>(-1:Circle)^qtag i,by
    constructor
    · intro w hw
      have hh := hq w hw
      simp only [tag,zsmul_eq_mul] at hh
      simp only [← zpow_mul]
      have he (S:Finset (I n)) : ∏ i∈S,(-1:Circle)^(qtag i*w i)=
          (-1:Circle)^(∑ i∈S,qtag i*w i) := by
        classical
        induction S using Finset.induction_on with
        | empty=>simp
        | insert i S hi ih=>simp [hi,ih,zpow_add]
      rw [he,show ∑ i,qtag i*w i=0 by simpa [mul_comm] using hh,zpow_zero]
    · simp [qtag]⟩

private theorem pair_flip_plus (hq:sound frequencies (qtag (n:=n))) (j:ZMod n) (hj:j≠0) :
    pairChar (p n) (r j) (clockFlip hq)≠1 := by
  norm_num [pairChar,clockFlip,qtag,p,r,hj]

private theorem pair_flip_minus (hq:sound frequencies (qtag (n:=n))) (j:ZMod n) (hj:j≠0) :
    pairChar (r (0:ZMod n)) (r j) (clockFlip hq)≠1 := by
  norm_num [pairChar,clockFlip,qtag,r,hj]

private theorem raw_pair_integrable (i j:I n) :
    Integrable (fun z : ClockPhase n=>(z.val i:ℂ)*starRingEnd ℂ (z.val j)) reference := by
  have h (k:I n) : Continuous (fun z:ClockPhase n=>(z.val k:ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply k).comp continuous_subtype_val)
  exact ((h i).mul (Complex.continuous_conj.comp (h j))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem ref_zero_left (hq:sound frequencies (qtag (n:=n))) (j:ZMod n) (hj:j≠0) :
    moments reference 0 j=0 := by
  have ha := reference_pair_zero_general (p n) (r j) (clockFlip hq) (pair_flip_plus hq j hj)
  have hb := reference_pair_zero_general (r (0:ZMod n)) (r j) (clockFlip hq) (pair_flip_minus hq j hj)
  let A := ((q n:ℂ)+1)/(2*(q n:ℂ))
  let B := ((q n:ℂ)-1)/(2*(q n:ℂ))
  have he (z:ClockPhase n) : coefficients z.val 0 * starRingEnd ℂ (coefficients z.val j) =
      A*((z.val (p n):ℂ)*starRingEnd ℂ (z.val (r j))) +
      B*((z.val (r 0):ℂ)*starRingEnd ℂ (z.val (r j))) := by
    simp [coefficients,hj,A,B]
    ring
  simp_rw [moments,he]
  rw [integral_add ((raw_pair_integrable (p n) (r j)).const_mul A)
      ((raw_pair_integrable (r 0) (r j)).const_mul B),integral_const_mul,integral_const_mul,ha,hb,mul_zero,mul_zero,add_zero]

theorem ref_zero_right (hq:sound frequencies (qtag (n:=n))) (j:ZMod n) (hj:j≠0) :
    moments reference j 0=0 := by
  have hh := congrArg (starRingEnd ℂ) (ref_zero_left hq j hj)
  unfold moments at hh
  rw [← integral_conj] at hh
  simp only [moments,map_mul,Complex.conj_conj,map_zero,mul_comm] at hh ⊢
  exact hh

theorem ref_raw (hn:5≤n) (i j:ZMod n) (hi:i≠0) (hj:j≠0) (hij:i≠j) (hij':i≠-j) :
    moments reference i j=0 := by
  have hne : lam i≠lam j := fun h=>(CyclePilotOddGapCount.lam_eq_iff i j).1 h |>.elim hij hij'
  have hq : 2<q n := by
    have h : (5:ℝ)≤n := by exact_mod_cast hn
    unfold q
    nlinarith [Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity),Real.sqrt_nonneg ((n:ℝ)+1)]
  have hp : 0 < |frequencies (r i)-frequencies (r j)| := by
    simp [frequencies,hi,hj,sub_ne_zero.mpr hne]
  have hb : |frequencies (r i)-frequencies (r j)| < 2*q n := by
    simp only [frequencies,ite_eq_right hi,ite_eq_right hj,abs_lt]
    constructor <;> linarith [(lam_bounds i).1,(lam_bounds i).2,(lam_bounds j).1,(lam_bounds j).2]
  simpa [moments,coefficients,hi,hj] using reference_pair_zero (r i) (r j) (pairChar_step_ne _ _ hp hb)

theorem reference_nonsquare (ho:Odd n) (hn:5≤n) (hq:sound frequencies (qtag (n:=n))) :
    (∫ z,readout z ∂(reference (n:=n)))=1 := by
  funext d
  let L : Lags n →L[ℝ] ℂ := ContinuousLinearMap.proj d
  change L (∫ z,readout z ∂(reference (n:=n)))=1
  rw [← L.integral_comp_comm (readout_integrable reference)]
  change (∫ z,∑ j,coefficients z.val (j+d.val)*starRingEnd ℂ (coefficients z.val j) ∂reference)=1
  rw [integral_finsetSum _ (fun j _=>pair_integrable reference _ _)]
  have hh := WheelOddMoments.odd_punctured_moment_general ho 0 (moments reference)
    (ref_zero_left hq) (ref_zero_right hq) reference_reflected (ref_raw hn) d.val d.property
  simpa [moments] using hh

/-- Integer spectral tags can be reduced modulo even groups AFTER the
wheel extension. Hence no inverse of 2 is needed in the finite target. -/
theorem reduce_integer_lift {m:ℕ} [NeZero m]
    (f:ZMod n→ℤ) (a:ℤ) (ha:(2:ℤ) • a=f 0) (hf:sound lam f)
    (hq:sound frequencies (qtag (n:=n))) :
    sound frequencies (fun i=>((liftTag f a i:ℤ):ZMod m)) := by
  have h := lift_sound f a ha (by intro x y h; change (2:ℤ)*x=2*y at h; omega) hf hq
  intro w hw
  have hh := congrArg (fun x:ℤ=>(x:ZMod m)) (h w hw)
  simpa [tag,zsmul_eq_mul,Int.cast_sum,Int.cast_mul] using hh

def f5 (j:ZMod 5) : ℤ := ([-6,1,2,2,1]:List ℤ)[j.val]!
def f7 (j:ZMod 7) : ℤ := ([-12,1,2,3,3,2,1]:List ℤ)[j.val]!

private theorem f5_sym : ∀ j:ZMod 5,f5 (-j)=f5 j := by decide
private theorem f7_sym : ∀ j:ZMod 7,f7 (-j)=f7 j := by decide
private theorem f5_fibre : ∀ j:ZMod 5,∑ l:Fin 5,f5 (j+(l:ℕ) • (1:ZMod 5))=0 := by decide
private theorem f7_fibre : ∀ j:ZMod 7,∑ l:Fin 7,f7 (j+(l:ℕ) • (1:ZMod 7))=0 := by decide
private theorem sep5 : ∀ i j:ZMod 5,i≠0→j≠0→i≠j→i≠ -j→(f5 i:ZMod 2)≠(f5 j:ZMod 2) := by decide
private theorem sep7 : ∀ i j:ZMod 7,i≠0→j≠0→i≠j→i≠ -j→(f7 i:ZMod 3)≠(f7 j:ZMod 3) := by decide

private theorem prime_sound_int (hp:n.Prime) (ho:Odd n) (f:ZMod n→ℤ)
    (hs:∀ j,f (-j)=f j) (hf:∀ j,∑ l:Fin n,f (j+(l:ℕ) • (1:ZMod n))=0) :
    sound lam f := by
  intro w hw
  apply real_relation_all_orders hp.one_lt w f _ hs
  · intro p hp' hd j
    have he := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd
    subst p
    simpa [Nat.div_self hp.pos] using hf j
  · intro j hj
    exact False.elim (odd_eigenvalue_ne_zero ho j hj)
  · simp only [freq] at hw
    simp only [eigenvalue_real]
    exact_mod_cast hw

private theorem hns5 : ¬IsSquare (5+1:ℕ) := by
  rintro ⟨a,ha⟩
  have h:a≤2 := by by_contra! h; nlinarith
  interval_cases a <;> norm_num at ha
private theorem hns7 : ¬IsSquare (7+1:ℕ) := by
  rintro ⟨a,ha⟩
  have h:a≤2 := by by_contra! h; nlinarith
  interval_cases a <;> norm_num at ha

theorem five_lateLaw (B:ℝ) (hB:0≤B) : lateLaw 5 B := by
  have hq := WheelClockArithmetic.clock_sound hns5
  let g : I 5→ZMod 2 := fun i=>((liftTag f5 (-3) i:ℤ):ZMod 2)
  have hg : sound frequencies g := reduce_integer_lift f5 (-3) (by decide)
    (prime_sound_int (by decide) (by decide) f5 f5_sym f5_fibre) hq
  apply odd_wheel_from_labels_with_reference (by decide) (by decide)
    (reference_nonsquare (by decide) (by decide) hq) B hB g hg hq (by simp [g,liftTag]) _
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
  intro i j hi hj hij hij'
  simpa [g,liftTag,r,hi,hj] using sep5 i j hi hj hij hij'

theorem seven_lateLaw (B:ℝ) (hB:0≤B) : lateLaw 7 B := by
  have hq := WheelClockArithmetic.clock_sound hns7
  let g : I 7→ZMod 3 := fun i=>((liftTag f7 (-6) i:ℤ):ZMod 3)
  have hg : sound frequencies g := reduce_integer_lift f7 (-6) (by decide)
    (prime_sound_int (by decide) (by decide) f7 f7_sym f7_fibre) hq
  apply odd_wheel_from_labels_with_reference (by decide) (by decide)
    (reference_nonsquare (by decide) (by decide) hq) B hB g hg hq (by simp [g,liftTag]) _
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
  intro i j hi hj hij hij'
  simpa [g,liftTag,r,hi,hj] using sep7 i j hi hj hij hij'

theorem all_odd_nonsquare (hn:5≤n) (ho:Odd n) (hns:¬IsSquare (n+1))
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases h5:n=5
  · exact (lateLaw_congr h5 B).mpr (five_lateLaw B hB)
  by_cases h7:n=7
  · exact (lateLaw_congr h7 B).mpr (seven_lateLaw B hB)
  exact WheelOddSeeds.odd_nonsquare_ge_nine (by obtain ⟨k,hk⟩:=ho; omega) ho hns B hB

#print axioms reference_nonsquare
#print axioms reduce_integer_lift
#print axioms five_lateLaw
#print axioms seven_lateLaw
#print axioms all_odd_nonsquare
end WheelSmall

