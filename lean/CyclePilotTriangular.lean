import CyclePilotNonsquare

/-! A triangular reflection decoder on a product. One step attaches
a lowest coordinate to an already decoded upper tuple.
The upper label's scaling may act componentwise in different fields. -/
noncomputable section
namespace CyclePilotTriangular
open Finset
variable {K X Y : Type*} [Field K]

def lower (P : K → K) (A : X → K) (r : X → X) (a : K) (x : X) : K :=
  P a * A x + P (-a) * A (r x)

theorem lower_reflect (P : K → K) (A : X → K) (r : X → X)
    (hr : Function.Involutive r) (a : K) (x : X) :
    lower P A r (-a) (r x) = lower P A r a x := by
  simp [lower, hr x, add_comm]

/-- The lower label reveals its own zero flag even when the upper
tuple is not yet decoded. -/
theorem zero_flag (P : K → K) (A : X → K) (r : X → X) (z : X)
    (hrz : r z = z) (hAz : A z = 1)
    (hA : ∀ x, x ≠ z → (A x ≠ 0 ∧ A (r x) = 0) ∨
      (A x = 0 ∧ A (r x) ≠ 0))
    (hP : Function.Injective P) (hP0 : P 0 = 0)
    (hp : ∀ a, P a + P (-a) = 0 ↔ a = 0) (a : K) (x : X) :
    lower P A r a x = 0 ↔ a = 0 := by
  have hzero (b : K) : P b = 0 ↔ b = 0 := by
    constructor
    · intro h
      exact hP (h.trans hP0.symm)
    · intro h
      simpa [h] using hP0
  by_cases hx : x = z
  · simpa [lower,hx,hrz,hAz] using hp a
  · rcases hA x hx with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [lower,ha,hb,hzero]
    · simp [lower,ha,hb,hzero]

/-- With the upper tuple fixed, a noncentral upper tuple fixes
the orientation and the lower label distinguishes the lower coordinate;
at the central tuple only its reflection pair is distinguished. -/
theorem lower_same (P : K → K) (A : X → K) (r : X → X) (z : X)
    (hrz : r z = z) (hAz : A z = 1)
    (hA : ∀ x, x ≠ z → (A x ≠ 0 ∧ A (r x) = 0) ∨
      (A x = 0 ∧ A (r x) ≠ 0))
    (hP : Function.Injective P)
    (hp : ∀ a b, P a + P (-a) = P b + P (-b) ↔ a=b ∨ a= -b)
    (a b : K) (x : X) (h : lower P A r a x = lower P A r b x) :
    a = b ∨ (x = z ∧ a = -b) := by
  by_cases hx : x = z
  · have hh := (hp a b).1 (by simpa [lower,hx,hrz,hAz] using h)
    exact hh.imp id (fun h => ⟨hx,h⟩)
  · rcases hA x hx with ⟨ha,hb⟩|⟨ha,hb⟩
    · left
      apply hP
      exact mul_right_cancel₀ ha (by simpa [lower,hb] using h)
    · left
      have hh : P (-a) = P (-b) := mul_right_cancel₀ hb (by simpa [lower,ha] using h)
      exact neg_injective (hP hh)

/-- Generic triangular step. The upper label U separates reflection
orbits. Lower zero flags determine the upper scaling; this scaling
is injective on the upper label space. -/
theorem triangular_step (P : K → K) (A : X → K) (r : X → X) (z : X)
    (hr : Function.Involutive r) (hrz : r z = z) (hAz : A z = 1)
    (hA : ∀ x, x ≠ z → (A x ≠ 0 ∧ A (r x) = 0) ∨
      (A x = 0 ∧ A (r x) ≠ 0))
    (hP : Function.Injective P) (hP0 : P 0 = 0)
    (hp0 : ∀ a, P a + P (-a) = 0 ↔ a = 0)
    (hp : ∀ a b, P a + P (-a) = P b + P (-b) ↔ a=b ∨ a= -b)
    (U : X → Y) (hU : ∀ x y, U x = U y ↔ x=y ∨ x=r y)
    (s : K → Y → Y) (hs : ∀ a, Function.Injective (s a))
    (hflag : ∀ a b, (a=0 ↔ b=0) → s a = s b)
    (a b : K) (x y : X) :
    (lower P A r a x, s a (U x)) = (lower P A r b y, s b (U y)) ↔
      (a=b ∧ x=y) ∨ (a= -b ∧ x=r y) := by
  have hneg (b : K) : s (-b) = s b := hflag _ _ (by simp)
  have hUz (y : X) : U (r y) = U y := (hU _ _).2 (Or.inr rfl)
  constructor
  · intro h
    have hL : lower P A r a x = lower P A r b y := congrArg Prod.fst h
    have hR : s a (U x) = s b (U y) := congrArg Prod.snd h
    have hf : a=0 ↔ b=0 := by
      rw [← zero_flag P A r z hrz hAz hA hP hP0 hp0 a x,
        ← zero_flag P A r z hrz hAz hA hP hP0 hp0 b y, hL]
    have hu : U x = U y := hs a (by rw [← hflag a b hf] at hR; exact hR)
    rcases (hU x y).1 hu with he|he
    · subst x
      rcases lower_same P A r z hrz hAz hA hP hp a b y hL with hab|⟨hy,hab⟩
      · exact Or.inl ⟨hab,rfl⟩
      · exact Or.inr ⟨hab,by rw [hy,hrz]⟩
    · subst x
      have hL' : lower P A r a (r y) = lower P A r (-b) (r y) := by
        rw [lower_reflect P A r hr b y]
        exact hL
      rcases lower_same P A r z hrz hAz hA hP hp a (-b) (r y) hL' with hab|⟨hy,hab⟩
      · exact Or.inr ⟨hab,rfl⟩
      · have hyz : y=z := by
          calc
            y = r (r y) := (hr y).symm
            _ = z := by rw [hy,hrz]
        exact Or.inl ⟨by simpa using hab,by rw [hy,hyz]⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · rw [lower_reflect P A r hr, hneg, hUz]

/-- Each new low-axis fibre sum is zero by the zero total of the
permutation and its reflected permutation. -/
theorem lower_harmonic_low [Fintype K] (P : K → K) (A : X → K)
    (r : X → X) (hP : ∑ a, P a = 0) (x : X) :
    ∑ a, lower P A r a x = 0 := by
  have hneg : (∑ a, P (-a)) = 0 := by
    calc
      _ = ∑ a, P a := Equiv.sum_comp (Equiv.neg K) P
      _ = 0 := hP
  simp [lower,sum_add_distrib,← sum_mul,hP,hneg]

/-- Each old-axis fibre remains harmonic when the masks have zero sums,
including along the reflected old fibre. -/
theorem lower_harmonic_upper {I : Type*} [Fintype I]
    (P : K → K) (A : X → K) (r : X → X) (f : I → X)
    (hA : ∑ i, A (f i) = 0) (hAr : ∑ i, A (r (f i)) = 0) (a : K) :
    ∑ i, lower P A r a (f i) = 0 := by
  simp [lower,sum_add_distrib,← mul_sum,hA,hAr]

/-- Componentwise scaling for an upper label: keep 1 at nonzero
lower coordinate and use 1 - |K| at zero. -/
def scaleCoeff {F : Type*} [Field F] [Fintype K] (a : K) : F := by
  classical
  exact if a=0 then 1 - (Fintype.card K : F) else 1

theorem scaleCoeff_sum {F : Type*} [Field F] [Fintype K] :
    ∑ a : K, (scaleCoeff a : F) = 0 := by
  classical
  simp only [scaleCoeff]
  rw [show (fun a : K => if a=0 then 1 - (Fintype.card K : F) else 1) =
      fun a => 1 - if a=0 then (Fintype.card K : F) else 0 by
        funext a; split_ifs <;> simp]
  simp [sum_sub_distrib]

theorem scaleCoeff_nonzero {F : Type*} [Field F] [Fintype K]
    (hc : (Fintype.card K : F) ≠ 1) (a : K) :
    (scaleCoeff a : F) ≠ 0 := by
  classical
  by_cases h : a=0
  · rw [scaleCoeff, if_pos h]
    exact sub_ne_zero.mpr (Ne.symm hc)
  · simp [scaleCoeff,h]

/-- Instantiate the decoder with the previously certified
finite-field permutation. The scale can be a heterogeneous product. -/
theorem exists_step [Fintype K] (hchar : ringChar K ≠ 2)
    (hcard : 5 ≤ Fintype.card K) (A : X → K) (r : X → X) (z : X)
    (hr : Function.Involutive r) (hrz : r z = z) (hAz : A z = 1)
    (hA : ∀ x, x ≠ z → (A x ≠ 0 ∧ A (r x) = 0) ∨
      (A x = 0 ∧ A (r x) ≠ 0))
    (U : X → Y) (hU : ∀ x y, U x = U y ↔ x=y ∨ x=r y)
    (s : K → Y → Y) (hs : ∀ a, Function.Injective (s a))
    (hflag : ∀ a b, (a=0 ↔ b=0) → s a = s b) :
    ∃ P : K → K, (∑ a, P a) = 0 ∧
      (∀ a x, lower P A r a x = 0 ↔ a=0) ∧
      (∀ a b x y, (lower P A r a x, s a (U x)) =
        (lower P A r b y, s b (U y)) ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x=r y)) := by
  obtain ⟨P,hP,hP0,hPs,hp0,hp⟩ := CyclePilotNonsquare.existsPermutation (K := K) hchar hcard
  exact ⟨P,hPs,zero_flag P A r z hrz hAz hA hP.1 hP0 hp0,
    triangular_step P A r z hr hrz hAz hA hP.1 hP0 hp0 hp U hU s hs hflag⟩

/-- Upper labels multiplied by the new low-axis multiplier become
harmonic along the new axis and retain their old harmonic fibres. -/
theorem scaled_harmonic {F I : Type*} [Field F] [Fintype K] [Fintype I]
    (U : X → F) (f : I → X) (hU : ∑ i, U (f i) = 0) (a : K) (x : X) :
    (∑ b : K, scaleCoeff b * U x) = 0 ∧
    (∑ i, scaleCoeff a * U (f i)) = 0 := by
  rw [← sum_mul, scaleCoeff_sum, zero_mul, ← mul_sum, hU, mul_zero]
  exact ⟨rfl,rfl⟩

/-- Reflection of the new upper coordinate reverses a nonzero sign. -/
def axisRef {h : ℕ} : CyclePilotHarmonicMask.Axis h → CyclePilotHarmonicMask.Axis h
  | none => none
  | some (b,i) => some (!b,i)

theorem axisRef_involutive {h : ℕ} : Function.Involutive (axisRef (h := h)) := by
  intro b
  rcases b with _|⟨b,i⟩
  · rfl
  · cases b <;> rfl

/-- The highest-coordinate orientation of the mask construction
changes sign under tuple reflection away from the all-zero tuple. -/
theorem reflect_orientation {h : ℕ} (o : X → Bool) (r : X → X) (z : X)
    (ho : ∀ x, x ≠ z → o (r x) = !(o x))
    (x : X) (b : CyclePilotHarmonicMask.Axis h)
    (hx : (x,b) ≠ (z,none)) :
    CyclePilotHarmonicMask.orient o (r x) (axisRef b) =
      !(CyclePilotHarmonicMask.orient o x b) := by
  rcases b with _|⟨b,i⟩
  · exact ho x (fun he => hx (by rw [he]))
  · rfl

/-- Conversion of an exact orientation support into the one-mask
split used by the triangular decoder. -/
theorem maskSplit (o : X → Bool) (A : X → K) (r : X → X) (z : X)
    (ho : ∀ x, x ≠ z → o (r x) = !(o x))
    (hA : ∀ x, A x ≠ 0 ↔ o x = true) (x : X) (hx : x ≠ z) :
    (A x ≠ 0 ∧ A (r x) = 0) ∨ (A x = 0 ∧ A (r x) ≠ 0) := by
  cases h : o x
  · right
    refine ⟨?_,(hA (r x)).2 (by simp [ho x hx,h])⟩
    simpa [h] using hA x
  · left
    refine ⟨(hA x).2 h,?_⟩
    simpa [ho x hx,h] using hA (r x)

/-- Componentwise scaler for a heterogeneous family of upper label fields. -/
def scaleAll {J : Type*} (F : J → Type*) [∀ j, Field (F j)] [Fintype K]
    (a : K) (u : ∀ j, F j) : ∀ j, F j :=
  fun j => scaleCoeff a * u j

theorem scaleAll_inj {J : Type*} (F : J → Type*) [∀ j, Field (F j)] [Fintype K]
    (hc : ∀ j, (Fintype.card K : F j) ≠ 1) (a : K) :
    Function.Injective (scaleAll F a) := by
  intro u v h
  funext j
  exact mul_left_cancel₀ (scaleCoeff_nonzero (hc j) a) (congrFun h j)

theorem scaleAll_flag {J : Type*} (F : J → Type*) [∀ j, Field (F j)] [Fintype K]
    (a b : K) (h : a=0 ↔ b=0) :
    scaleAll F a = scaleAll F b := by
  classical
  funext u j
  by_cases ha : a=0
  · simp [scaleAll,scaleCoeff,ha,h.mp ha]
  · have hb : b ≠ 0 := fun hb => ha (h.mpr hb)
    simp [scaleAll,scaleCoeff,ha,hb]

#print axioms scaleAll_inj
#print axioms scaleAll_flag
#print axioms axisRef_involutive
#print axioms reflect_orientation
#print axioms maskSplit
#print axioms exists_step
#print axioms scaled_harmonic
#print axioms zero_flag
#print axioms lower_same
#print axioms triangular_step
#print axioms lower_harmonic_low
#print axioms lower_harmonic_upper
#print axioms scaleCoeff_sum
#print axioms scaleCoeff_nonzero
end CyclePilotTriangular
