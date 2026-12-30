import WheelOddSquareLarge
import CyclePilotProjectionCyclotomic

noncomputable section
namespace WheelRootTag
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddReference WheelLabelLaw WheelCycleLift
open CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotProjection CyclePilotAxis
variable {n:ℕ} [NeZero n] {F:Type} [AddCommGroup F]

/-- Lift a harmonic full-root tag to a resonant wheel without dividing
by two in its target group. This is valid even for groups with 2-torsion. -/
def rootTag (f:ZMod n→F) (s:ℤ) : I n→F
  | .inl _ => s • f 0
  | .inr (.inl _) => (1+s) • f 0
  | .inr (.inr k) => if k=0 then (1-s) • f 0 else f k+f (-k)

def rootWord (s:ℤ) (w:I n→ℤ) (j:ZMod n) : ℤ :=
  if j=0 then s*w (.inl ())+(1+s)*w (p n)+(1-s)*w (r 0)
  else w (r j)+w (r (-j))

/-- The root relation is exactly the original frequency relation, with
the integer clock included. -/
theorem rootWord_readout (s:ℤ) (hs:q n=(s:ℝ)) (w:I n→ℤ) :
    (∑ j:ZMod n,(rootWord s w j:ℂ)*chi j)=(freq frequencies w:ℂ) := by
  classical
  have he : ∑ j:ZMod n,(rootWord s w j:ℂ)*chi j =
    ∑ j:ZMod n,((if j=0 then (s*w (.inl ())+(1+s)*w (p n)+(1-s)*w (r 0):ℤ) else 0):ℂ)*chi j+
    ∑ j:ZMod n,((if j=0 then 0 else w (r j):ℤ):ℂ)*chi j+
    ∑ j:ZMod n,((if j=0 then 0 else w (r (-j)):ℤ):ℂ)*chi j := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h:j=0 <;> simp [rootWord,h,Int.cast_add] <;> ring
  rw [he]
  have hzero : ∑ j:ZMod n,((if j=0 then (s*w (.inl ())+(1+s)*w (p n)+(1-s)*w (r 0):ℤ) else 0):ℂ)*chi j =
      (s*w (.inl ())+(1+s)*w (p n)+(1-s)*w (r 0):ℤ) := by
    simp [Int.cast_ite,ite_mul]
  rw [hzero]
  let e : ZMod n≃ZMod n := Equiv.neg _
  have hneg : (∑ j:ZMod n,((if j=0 then 0 else w (r (-j)):ℤ):ℂ)*chi j)=
      ∑ j:ZMod n,((if j=0 then 0 else w (r j):ℤ):ℂ)*chi (-j) := by
    have h := e.sum_comp (fun j:ZMod n=>((if j=0 then 0 else w (r (-j)):ℤ):ℂ)*chi j)
    simpa [e,neg_eq_zero] using h.symm
  rw [hneg,add_assoc,← sum_add_distrib]
  have hsum : (∑ j:ZMod n,(((if j=0 then 0 else w (r j):ℤ):ℂ)*chi j+
      ((if j=0 then 0 else w (r j):ℤ):ℂ)*chi (-j))) =
      ∑ j:ZMod n,if j=0 then 0 else (w (r j):ℂ)*(lam j:ℂ) := by
    apply sum_congr rfl
    intro j _
    by_cases h:j=0
    · simp [h]
    · simp [h,← eigenvalue_real,CyclePilotFourier.eigenvalue,chi]; ring
  rw [hsum]
  simp only [freq,Fintype.sum_sum_type,Fintype.sum_unique,frequencies,hs]
  push_cast
  simp only [apply_ite,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_intCast]
  have hsum' : (∑ j:ZMod n,if j=0 then (w (r j):ℂ)*(1-(s:ℂ)) else (w (r j):ℂ)*(lam j:ℂ)) =
      ∑ j:ZMod n,((if j=0 then 0 else (w (r j):ℂ)*(lam j:ℂ))+
        if j=0 then (w (r 0):ℂ)*(1-(s:ℂ)) else 0) := by
    apply sum_congr rfl
    intro j _
    by_cases h:j=0 <;> simp [h]
  rw [hsum',sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  simp only [p,r]
  ring

theorem rootTag_readout (f:ZMod n→F) (s:ℤ) (w:I n→ℤ) :
    tag f (rootWord s w)=tag (rootTag f s) w := by
  classical
  let e : ZMod n≃ZMod n := Equiv.neg _
  have hs : ∑ j:ZMod n,(if j=0 then 0 else w (r (-j))) • f j =
      ∑ j:ZMod n,(if j=0 then 0 else w (r j)) • f (-j) := by
    have h:=e.sum_comp (fun j:ZMod n=>(if j=0 then 0 else w (r (-j))) • f j)
    simpa [e,neg_eq_zero] using h.symm
  have he : tag f (rootWord s w)=
      (∑ j:ZMod n,(if j=0 then s*w (.inl ())+(1+s)*w (p n)+(1-s)*w (r 0) else 0) • f j)+
      (∑ j:ZMod n,(if j=0 then 0 else w (r j)) • f j)+
      ∑ j:ZMod n,(if j=0 then 0 else w (r (-j))) • f j := by
    unfold tag
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h:j=0 <;> simp [rootWord,h,add_smul]
  rw [he,hs]
  simp only [ite_smul,zero_smul,sum_ite_eq',if_pos (mem_univ _)]
  simp only [tag,Fintype.sum_sum_type,Fintype.sum_unique,rootTag]
  have hsum : ∑ j:ZMod n,w (r j) • (if j=0 then (1-s) • f 0 else f j+f (-j)) =
    ∑ j:ZMod n,((if j=0 then 0 else w (r j) • f j)+
      (if j=0 then 0 else w (r j) • f (-j))+
      (if j=0 then w (r 0) • (1-s) • f 0 else 0)) := by
    apply sum_congr rfl
    intro j _
    by_cases h:j=0 <;> simp [h,smul_add]
  rw [hsum,sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  simp only [add_smul,smul_add,smul_smul,add_mul,one_mul,mul_one]
  -- Scalar commutativity and additive rearrangement.
  simp only [mul_comm s (w (.inl ())),mul_comm (1+s) (w (p n)),mul_comm (1-s) (w (r 0))]
  simp only [p,mul_comm s (w (Sum.inr (Sum.inl ())))]
  abel

theorem rootTag_sound (hn:1<n) (s:ℤ) (hs:q n=(s:ℝ)) (f:ZMod n→F)
    (hf:∀ p:ℕ,p.Prime→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0) :
    sound frequencies (rootTag f s) := by
  intro w hw
  rw [← rootTag_readout f s w]
  apply full_root_relation_preserved hn _ f _ hf
  rw [rootWord_readout s hs w,hw]
  norm_num

#print axioms rootWord_readout
#print axioms rootTag_readout
#print axioms rootTag_sound
end WheelRootTag
