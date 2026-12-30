import WheelPuncturedLaw

/-! Unified finite phase-law interface for nonconstant ordinary rows.
All intermediate prime-introduction laws share zero anomalous and selected
distinguished-power moments, but need not yet have uniform D margin. -/
noncomputable section
namespace WheelPuncturedRows
open scoped BigOperators ComplexConjugate
open Finset CyclePilotCoreFiniteRetarget CyclePilotCorrelation CyclePilotPhaseCriterion
variable {N : ℕ} [NeZero N] {J K : Type} [Fintype J] [Fintype K]

structure RowLaw (N : ℕ) [NeZero N] (J : Type) [Fintype J]
    (D : ZMod N→ℝ) where
  weight : J→ℝ
  phase : J→ZMod N→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  legal : ∀ a,legal lam (phase a)
  reflect : ∀ a i,phase a (-i)=phase a i
  difference : ∀ h : ZMod N,h≠0 →
    (∑ a,(weight a:ℂ)*WheelPuncturedLaw.D (phase a) h)=(D h:ℂ)
  anomalous : ∀ h : ZMod N,
    (∑ a,(weight a:ℂ)*WheelPuncturedLaw.S (phase a) h)=0
def toMargin {D : ZMod N→ℝ} 
    (A : RowLaw N J D) (δ : ℝ) (hD : ∀ h≠0,D h= -δ) :
    WheelPuncturedLaw.Law N J δ where
  weight := A.weight
  phase := A.phase
  nonneg := A.nonneg
  mass := A.mass
  legal := A.legal
  reflect := A.reflect
  difference := by
    intro h hh
    rw [A.difference h hh,hD h hh]
    push_cast
    rfl
  anomalous := A.anomalous

variable {D E : ZMod N→ℝ} 

private def mixW (A : RowLaw N J D) (B : RowLaw N K E) (θ : ℝ) : J⊕K→ℝ :=
  Sum.elim (fun a=>θ*A.weight a) (fun a=>(1-θ)*B.weight a)

private def mixZ (A : RowLaw N J D) (B : RowLaw N K E) : J⊕K→ZMod N→Circle :=
  Sum.elim A.phase B.phase

private theorem mixMoment (A : RowLaw N J D) (B : RowLaw N K E) (θ : ℝ)
    (f : (ZMod N→Circle)→ℂ) :
    ∑ a : J⊕K, (mixW A B θ a:ℂ)*f (mixZ A B a) =
      (θ:ℂ)*(∑ a,(A.weight a:ℂ)*f (A.phase a))+
      ((1-θ:ℝ):ℂ)*(∑ a,(B.weight a:ℂ)*f (B.phase a)) := by
  rw [Fintype.sum_sum_type]
  simp only [mixW,mixZ,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,← mul_sum]

def blend (A : RowLaw N J D) (B : RowLaw N K E)
    (θ : ℝ) (hθ : 0≤θ) (hθ1 : θ≤1) :
    RowLaw N (J⊕K) (fun h=>θ*D h+(1-θ)*E h) where
  weight := mixW A B θ
  phase := mixZ A B
  nonneg := by
    rintro (a|b)
    · exact mul_nonneg hθ (A.nonneg a)
    · exact mul_nonneg (sub_nonneg.mpr hθ1) (B.nonneg b)
  mass := by
    rw [Fintype.sum_sum_type]
    simp only [mixW,Sum.elim_inl,Sum.elim_inr,← mul_sum,A.mass,B.mass,mul_one]
    ring
  legal := by rintro (a|b); exact A.legal a; exact B.legal b
  reflect := by rintro (a|b) i; exact A.reflect a i; exact B.reflect b i
  difference := by
    intro h hh
    change ∑ a : J⊕K,(mixW A B θ a:ℂ)*WheelPuncturedLaw.D (mixZ A B a) h=_
    rw [mixMoment A B θ (fun z=>WheelPuncturedLaw.D z h),A.difference h hh,B.difference h hh]
    push_cast
    rfl
  anomalous := by
    intro h
    change ∑ a : J⊕K,(mixW A B θ a:ℂ)*WheelPuncturedLaw.S (mixZ A B a) h=_
    rw [mixMoment A B θ (fun z=>WheelPuncturedLaw.S z h),A.anomalous h,B.anomalous h]
    ring
/-- The two-law balance: positive exception law has cross -c and pure P;
balanced negative law has cross 0 and pure -A. The convex law has the
same negative margin in every nonzero displacement. -/
theorem balance (pure : ZMod N→Prop) [DecidablePred pure] (c P A : ℝ)
    (hc : 0<c) (hA : 0<A) (hP : 0<P+c)
    (L : RowLaw N J (fun h=>if pure h then P else -c))
    (M : RowLaw N K (fun h=>if pure h then -A else 0)) :
    Nonempty (WheelPuncturedLaw.Law N (J⊕K) (c*A/(A+P+c))) := by
  let θ := A/(A+P+c)
  have hd : 0<A+P+c := by linarith
  have hθ : 0≤θ := div_nonneg hA.le hd.le
  have hθ1 : θ≤1 := (div_le_one hd).2 (by linarith)
  apply Nonempty.intro
  apply toMargin (blend L M θ hθ hθ1) (c*A/(A+P+c))
  intro h hh
  by_cases he:pure h <;> simp only [he,ite_true,ite_false,mul_zero,add_zero] <;>
    dsimp [θ] <;> field_simp <;> ring

#print axioms toMargin
#print axioms blend
#print axioms balance
end WheelPuncturedRows

