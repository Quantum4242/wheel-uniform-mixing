import WheelRootTag

noncomputable section
namespace WheelNonsquareRoot
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddReference WheelLabelLaw WheelCycleLift WheelRootTag
open CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotProjection CyclePilotAxis
variable {n:ℕ} [NeZero n] {F:Type} [AddCommGroup F]

theorem rootWord_general (s:ℤ) (w:I n→ℤ) :
    (∑ j:ZMod n,(rootWord s w j:ℂ)*chi j)=(freq frequencies w:ℂ)+((s:ℂ)-(q n:ℂ))*((tag qtag w:ℤ):ℂ) := by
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
  simp only [freq,Fintype.sum_sum_type,Fintype.sum_unique,frequencies]
  push_cast
  simp only [apply_ite,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_intCast]
  have hsum' : (∑ j:ZMod n,if j=0 then (w (r j):ℂ)*(1-(q n:ℂ)) else (w (r j):ℂ)*(lam j:ℂ)) =
      ∑ j:ZMod n,((if j=0 then 0 else (w (r j):ℂ)*(lam j:ℂ))+
        if j=0 then (w (r 0):ℂ)*(1-(q n:ℂ)) else 0) := by
    apply sum_congr rfl
    intro j _
    by_cases h:j=0 <;> simp [h]
  rw [hsum',sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  rw [tag_q_formula]
  push_cast
  simp only [p,r]
  ring

/-- The same full-root label works on a nonsquare clock independently
of its sign, including targets with 2-torsion. -/
theorem rootTag_nonsquare (hn:1<n) (hq:sound frequencies (qtag (n:=n))) (f:ZMod n→F)
    (hf:∀ p:ℕ,p.Prime→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0) :
    sound frequencies (rootTag f 0) := by
  intro w hw
  rw [← rootTag_readout f 0 w]
  apply full_root_relation_preserved hn _ f _ hf
  rw [rootWord_general,hw,hq w hw]
  norm_num

#print axioms rootWord_general
#print axioms rootTag_nonsquare
end WheelNonsquareRoot
