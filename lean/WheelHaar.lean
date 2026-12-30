import WheelLagRank
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace WheelHaar
open Set Finset MeasureTheory CyclePilotPhaseCriterion WheelPhaseLaw WheelMeasureLaw
open scoped Topology
variable {n : ℕ} [NeZero n]

/-- Closed subgroup of legal phases with real clock sign. Its translate
by one exact clock sample is precisely the allowed clock phase space. -/
def G : Subgroup (I n → Circle) where
  carrier := {z | legal frequencies z ∧ (z (.inl ()))^2=1}
  one_mem' := by simp [legal]
  mul_mem' := by
    rintro a b ⟨ha,ha2⟩ ⟨hb,hb2⟩
    constructor
    · intro w hw
      simp only [Pi.mul_apply,mul_zpow,prod_mul_distrib,ha w hw,hb w hw,mul_one]
    · simp only [Pi.mul_apply,mul_pow,ha2,hb2,mul_one]
  inv_mem' := by
    rintro a ⟨ha,ha2⟩
    constructor
    · intro w hw
      simp only [Pi.inv_apply,inv_zpow,prod_inv_distrib,ha w hw,inv_one]
    · simp only [Pi.inv_apply,inv_pow,ha2,inv_one]

theorem G_closed : IsClosed (G (n:=n) : Set (I n→Circle)) := by
  change IsClosed {z : I n→Circle | legal frequencies z ∧ (z (.inl ()))^2=1}
  exact (CyclePilotApproxCriterion.relationSpace_closed (frequencies (n:=n))).inter
    (isClosed_eq ((continuous_apply (Sum.inl () : I n)).pow 2) continuous_const)

instance : CompactSpace (G (n:=n)) := isCompact_iff_compactSpace.mp G_closed.isCompact
instance : MeasurableSpace (G (n:=n)) := borel _
instance : BorelSpace (G (n:=n)) := ⟨rfl⟩

def normalizedHaar : Measure (G (n:=n)) :=
  Measure.haarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩

instance : IsProbabilityMeasure (normalizedHaar (n:=n)) :=
  ⟨Measure.haarMeasure_self⟩
instance : (normalizedHaar (n:=n)).IsHaarMeasure := by
  unfold normalizedHaar
  infer_instance

/-- Character integrals are killed by any group element on which the
character is nontrivial. This also applies to products of coordinates. -/
theorem haar_character_zero (f : G (n:=n) →* ℂ) (g : G (n:=n)) (hg : f g≠1) :
    (∫ x,f x ∂normalizedHaar)=0 := by
  have h := integral_mul_left_eq_self (μ:=normalizedHaar (n:=n)) (fun x=>f x) g
  simp_rw [map_mul,integral_const_mul] at h
  apply (mul_eq_zero.mp (show (f g-1)*(∫ x,f x ∂normalizedHaar)=0 by linear_combination h)).resolve_left
  exact sub_ne_zero.mpr hg

theorem clock_sq (z : Circle) : z ∈ clockSet ↔ z^2 = -1 := by
  change (z:ℂ).re=0 ↔ z^2 = -1
  have hz := Circle.normSq_coe z
  have hnorm : (z:ℂ).re^2+(z:ℂ).im^2=1 := by
    simpa [Complex.normSq_apply,pow_two] using hz
  constructor
  · intro h
    apply Subtype.ext
    change ((z:ℂ)^2) = (-1:ℂ)
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,h]
    nlinarith
  · intro h
    have he := congrArg (fun z:Circle=>(z:ℂ).re) h
    change (((z:ℂ)^2).re) = -1 at he
    simp only [pow_two,Complex.mul_re] at he
    nlinarith [sq_nonneg (z:ℂ).re]

theorem base_clock :
    timePhase (frequencies (n:=n)) (Real.pi/(2*q n)) (.inl ()) ∈ clockSet := by
  apply (clock_at_time _).mpr
  have hq : q n≠0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  rw [show Real.pi/(2*q n)*q n=Real.pi/2 by field_simp,
    Real.sin_pi_div_two]
  norm_num

def base : ClockPhase n :=
  ⟨timePhase frequencies (Real.pi/(2*q n)),timePhase_legal _ _,base_clock⟩

theorem legal_mul (a b : I n→Circle) (ha : legal frequencies a) (hb : legal frequencies b) :
    legal frequencies (a*b) := by
  intro w hw
  simp only [Pi.mul_apply,mul_zpow,prod_mul_distrib,ha w hw,hb w hw,mul_one]

theorem legal_inv (a : I n→Circle) (ha : legal frequencies a) :
    legal frequencies a⁻¹ := by
  intro w hw
  simp only [Pi.inv_apply,inv_zpow,prod_inv_distrib,ha w hw,inv_one]

def translate (g : G (n:=n)) : ClockPhase n :=
  ⟨base.val*g.val, legal_mul _ _ base.property.1 g.property.1, by
    apply (clock_sq _).mpr
    simp only [Pi.mul_apply,mul_pow,(clock_sq _).mp base.property.2,g.property.2,mul_one]⟩

theorem translate_surjective : Function.Surjective (translate (n:=n)) := by
  intro z
  let g : G (n:=n) := ⟨base.val⁻¹*z.val, legal_mul _ _ (legal_inv _ base.property.1) z.property.1,by
    simp only [Pi.mul_apply,Pi.inv_apply,mul_pow,inv_pow,(clock_sq _).mp base.property.2,(clock_sq _).mp z.property.2]
    simp⟩
  refine ⟨g,Subtype.ext ?_⟩
  change base.val*(base.val⁻¹*z.val)=z.val
  simp

theorem translate_continuous : Continuous (translate (n:=n)) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

def reference : Measure (ClockPhase n) := Measure.map translate normalizedHaar
instance : IsProbabilityMeasure (reference (n:=n)) := by
  constructor
  rw [reference,Measure.map_apply translate_continuous.measurable MeasurableSet.univ]
  simp
instance : (reference (n:=n)).IsOpenPosMeasure :=
  translate_continuous.isOpenPosMeasure_map (μ:=normalizedHaar) translate_surjective

def step : G (n:=n) :=
  ⟨timePhase frequencies (Real.pi/q n),timePhase_legal _ _, by
    change Circle.exp (q n*(Real.pi/q n))^2=1
    have hq : q n≠0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    rw [show q n*(Real.pi/q n)=Real.pi by field_simp,sq,← Circle.exp_add,
      show Real.pi+Real.pi=2*Real.pi by ring,Circle.exp_two_pi]⟩

def pairChar (i j : I n) : G (n:=n) →* ℂ where
  toFun g := (g.val i:ℂ)*starRingEnd ℂ (g.val j)
  map_one' := by simp
  map_mul' a b := by
    change ((a.val i*b.val i:Circle):ℂ)*starRingEnd ℂ ((a.val j*b.val j:Circle):ℂ)=_
    simp only [Circle.coe_mul,map_mul]
    ring

/-- The reference law's unequal-frequency moments vanish exactly
unless the gap resonates with the clock step. -/
theorem reference_pair_zero_general (i j : I n) (g : G (n:=n))
    (hnr : pairChar i j g≠1) :
    (∫ z : ClockPhase n,(z.val i:ℂ)*starRingEnd ℂ (z.val j) ∂reference)=0 := by
  rw [reference,integral_map translate_continuous.measurable.aemeasurable]
  · have hh (g : G (n:=n)) :
        ((translate g).val i:ℂ)*starRingEnd ℂ ((translate g).val j) =
          ((base.val i:ℂ)*starRingEnd ℂ (base.val j))*pairChar i j g := by
      simp only [translate,Pi.mul_apply,Circle.coe_mul,map_mul,pairChar,MonoidHom.coe_mk,OneHom.coe_mk]
      ring
    simp_rw [hh,integral_const_mul,haar_character_zero _ _ hnr,mul_zero]
  · have hcont (k:I n) : Continuous (fun z:ClockPhase n=>(z.val k:ℂ)) :=
      continuous_subtype_val.comp ((continuous_apply k).comp continuous_subtype_val)
    exact ((hcont i).mul (Complex.continuous_conj.comp (hcont j))).aestronglyMeasurable

theorem reference_pair_zero (i j : I n) (hnr : pairChar i j (step (n:=n))≠1) :
    (∫ z : ClockPhase n,(z.val i:ℂ)*starRingEnd ℂ (z.val j) ∂reference)=0 :=
  reference_pair_zero_general i j _ hnr

theorem pairChar_step (i j : I n) :
    pairChar i j (step (n:=n)) =
      Complex.exp ((((frequencies i-frequencies j)*(Real.pi/q n):ℝ):ℂ)*Complex.I) := by
  simp only [pairChar,MonoidHom.coe_mk,OneHom.coe_mk,step,timePhase,Circle.coe_exp,← Complex.exp_conj,
    ← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem pairChar_step_ne (i j : I n)
    (h : 0 < |frequencies i-frequencies j|)
    (hsmall : |frequencies i-frequencies j| < 2*q n) :
    pairChar i j (step (n:=n))≠1 := by
  intro he
  rw [pairChar_step] at he
  have hc : Circle.exp ((frequencies i-frequencies j)*(Real.pi/q n))=1 := by
    apply Subtype.ext
    simpa only [Circle.coe_exp,Circle.coe_one] using he
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp hc
  have hq : 0<q n := Real.sqrt_pos.2 (by positivity)
  have hπ := Real.pi_pos
  have hgap : frequencies i-frequencies j = (k:ℝ)*(2*q n) := by
    apply mul_left_cancel₀ (ne_of_gt hπ)
    have hh := (div_eq_iff hq.ne').mp (by
      simpa only [mul_div_assoc] using hk :
      (frequencies i-frequencies j)*Real.pi/q n = (k:ℝ)*(2*Real.pi))
    linear_combination hh
  rw [hgap,abs_mul,abs_of_nonneg (by positivity : 0≤2*q n)] at h hsmall
  have hk1 : |(k:ℝ)|<1 := by nlinarith
  have hk0 : k=0 := by
    have h' := abs_lt.mp hk1
    have ha : (-1:ℤ)<k := by exact_mod_cast h'.1
    have hb : k<1 := by exact_mod_cast h'.2
    omega
  simp [hk0] at h

#print axioms clock_sq
#print axioms translate_surjective
#print axioms translate_continuous
#print axioms reference_pair_zero
#print axioms pairChar_step
#print axioms pairChar_step_ne
#print axioms reference_pair_zero_general
#print axioms G_closed
#print axioms haar_character_zero
end WheelHaar

