import WheelPhysical
import WheelClockTransfer

noncomputable section
namespace WheelPhaseLaw
open Set Finset Filter CyclePilotPhaseCriterion WheelSpectrum WheelPhysical
open scoped BigOperators Topology
variable {n : ℕ} [NeZero n]

abbrev I (n : ℕ) := Unit ⊕ V n
abbrev Lags (n : ℕ) [NeZero n] := {d : ZMod n // d ≠ 0} → ℂ

def q (n : ℕ) : ℝ := Real.sqrt (n+1)
def frequencies : I n → ℝ
  | .inl _ => q n
  | .inr (.inl _) => 1+q n
  | .inr (.inr k) => if k=0 then 1-q n else CyclePilotCorrelation.lam k

def clockSet : Set Circle := {z | (z:ℂ).re=0}

theorem clock_closed : IsClosed clockSet :=
  isClosed_eq (Complex.continuous_re.comp continuous_subtype_val) continuous_const

def coefficients (z : I n → Circle) (k : ZMod n) : ℂ :=
  if k=0 then
    ((((q n:ℝ):ℂ)+1)*(z (.inr (.inl ())):ℂ)+
      (((q n:ℝ):ℂ)-1)*(z (.inr (.inr 0)):ℂ))/(2*((q n:ℝ):ℂ))
  else z (.inr (.inr k))

def lags (z : I n → Circle) : Lags n :=
  fun d=>WheelFourier.corr (coefficients z) d.val

theorem coefficients_at_time (t : ℝ) (k : ZMod n) :
    coefficients (timePhase frequencies t) k = rimPhase ((q n:ℝ):ℂ) t k := by
  have he (a : ℝ) : ((Circle.exp (a*t):Circle):ℂ) = phase t (a:ℂ) := by
    rw [Circle.coe_exp,phase]
    congr 1
    push_cast
    ring
  by_cases hk:k=0
  · subst k
    simp [coefficients,rimPhase,timePhase,frequencies,he,Complex.ofReal_add,Complex.ofReal_sub]
  · simp [coefficients,rimPhase,timePhase,frequencies,hk,he,CyclePilotCorrelation.eigenvalue_real]

theorem clock_at_time (t : ℝ) :
    timePhase (frequencies (n:=n)) t (.inl ()) ∈ clockSet ↔ Real.sin (t*q n)^2=1 := by
  change ((Circle.exp (q n*t):Circle):ℂ).re=0 ↔ _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_comm]
  constructor
  · intro h
    nlinarith [Real.sin_sq_add_cos_sq (t*q n)]
  · intro h
    nlinarith [Real.sin_sq_add_cos_sq (t*q n)]

omit [NeZero n] in
theorem coefficients_continuous (k : ZMod n) :
    Continuous (fun z : I n → Circle => coefficients z k) := by
  have h (j : I n) : Continuous (fun z : I n → Circle => (z j:ℂ)) :=
    continuous_subtype_val.comp (continuous_apply j)
  by_cases hk:k=0
  · subst k
    simp only [coefficients,ite_true]
    fun_prop
  · simp only [coefficients,ite_eq_right hk]
    exact h _

theorem lags_continuous : Continuous (lags (n:=n)) := by
  apply continuous_pi
  intro d
  unfold lags WheelFourier.corr
  apply continuous_finsetSum
  intro k _
  exact (coefficients_continuous (k+d.val)).mul
    (Complex.continuous_conj.comp (coefficients_continuous k))

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact graph-wide UAM from a strict phase-space certificate in ANY
relative linear subspace containing the legal clock lag vectors.
No approximate observation is passed off as an exact law. -/
theorem wheel_law_from_strict_certificate (hn : 3 ≤ n) (B : ℝ) (hB : 0 ≤ B)
    (S : Submodule ℝ (Lags n)) (P : Lags n →L[ℝ] S)
    (hP : ∀ z, legal frequencies z → z (.inl ()) ∈ clockSet → (P (lags z):Lags n)=lags z)
    (h : (0:S) ∈ interior (closure (convexHull ℝ
      ((P ∘ lags) '' {z | legal frequencies z ∧ z (.inl ()) ∈ clockSet})))) :
    ∃ (K : Type) (_ : Fintype K) (t w : K → ℝ),
      Fintype.card K ≤ Module.finrank ℝ S + 1 ∧ Function.Injective t ∧
      (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j : V n, (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (H : Matrix (V n) (V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  have hq : q n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  obtain ⟨K,hK,t,w,hcard,hinj,ht,hw,hm,hs⟩ :=
    WheelClockTransfer.clock_law frequencies (.inl ()) hq clockSet clock_closed B hB
      (P ∘ lags) (P.continuous.comp lags_continuous) h
  let _ : Fintype K := hK
  refine ⟨K,hK,t,w,hcard,hinj,fun k=>(ht k).1,hw,hm,?_⟩
  apply wheel_uam_from_nonzero_lags hn t w hm (fun k=>(clock_at_time (n:=n) (t k)).mp (ht k).2)
  intro d hd
  have hh := congrArg (fun v : S => (v : Lags n)) hs
  change (S.subtype (∑ k,w k • P (lags (timePhase frequencies (t k))))) = S.subtype 0 at hh
  rw [map_sum,map_zero] at hh
  
  have hfix (k : K) : (P (lags (timePhase frequencies (t k))):Lags n)=lags (timePhase frequencies (t k)) := hP _ (timePhase_legal frequencies _) (ht k).2
  simp only [map_smul,Submodule.subtype_apply,hfix] at hh
  have hh' := congrFun hh (⟨d,hd⟩ : {d : ZMod n // d≠0})
  change (∑ k,w k • lags (timePhase frequencies (t k))) ⟨d,hd⟩ = 0 at hh'
  rw [Finset.sum_apply] at hh'
  have hcoeff (k : K) : coefficients (timePhase frequencies (t k)) =
      rimPhase ((q n:ℝ):ℂ) (t k) := funext (coefficients_at_time (t k))
  simp only [Pi.smul_apply,Complex.real_smul,lags,hcoeff] at hh'
  change (∑ k,(w k:ℂ)*WheelFourier.corr (rimPhase ((q n:ℝ):ℂ) (t k)) d)=0
  exact hh' 

#print axioms coefficients_at_time
#print axioms clock_at_time
#print axioms lags_continuous
#print axioms wheel_law_from_strict_certificate
end WheelPhaseLaw

