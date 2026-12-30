import CyclePilotRootAuxiliaryHaar
import CyclePilotWordPhaseAlgebra

/-! Finite auxiliary Haar extension of any base phase law: all selected
integer words have exact product expectation, with zero iff a tested
auxiliary charge vector is nonzero. -/
noncomputable section
namespace CyclePilotAuxiliaryWordMoments
open scoped BigOperators
open Finset CyclePilotRootAuxiliaryHaar CyclePilotWordPhaseAlgebra
variable {X K I J : Type} [Fintype X] [Fintype K] [Fintype I] [Fintype J] [DecidableEq K]

def charge (c : X→K→ℂ) (w : X→ℤ) (k : K) : ℂ := ∑ x,(w x:ℂ)*c x k

def auxPhase (c : X→K→ℂ) (s : ℝ) (t : K→ℝ) (x : X) : Circle :=
  ∏ k,Circle.exp (plane s (c x k)*t k)

def extendPhase (z : J→X→Circle) (c : X→K→ℂ) (s : ℝ)
    (t : K→ℝ) (j : J) (x : X) : Circle := z j x*auxPhase c s t x

private theorem exp_sum {A : Type*} (S : Finset A) (f : A→ℝ) :
    Circle.exp (∑ a∈S,f a)=∏ a∈S,Circle.exp (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha,prod_insert ha,Circle.exp_add,ih]

private theorem plane_linear (c : X→K→ℂ) (w : X→ℤ) (s : ℝ) (k : K) :
    ∑ x,(w x:ℝ)*plane s (c x k) = plane s (charge c w k) := by
  unfold plane charge
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,add_zero]
  simp_rw [mul_add,show ∀ x:X,(w x:ℝ)*(s*(c x k).im)=s*((w x:ℝ)*(c x k).im) by intro;ring]
  rw [sum_add_distrib,← mul_sum]

theorem aux_word (c : X→K→ℂ) (s : ℝ) (t : K→ℝ) (w : X→ℤ) :
    wordPhase (auxPhase c s t) w = ∏ k,Circle.exp (plane s (charge c w k)*t k) := by
  unfold wordPhase auxPhase
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro k _
  simp_rw [← Circle.exp_intCast_mul]
  rw [← exp_sum]
  congr 1
  simp_rw [← mul_assoc]
  rw [← sum_mul,plane_linear]

theorem extend_word (z : J→X→Circle) (c : X→K→ℂ) (s : ℝ)
    (t : K→ℝ) (j : J) (w : X→ℤ) :
    wordPhase (extendPhase z c s t j) w =
      wordPhase (z j) w * ∏ k,Circle.exp (plane s (charge c w k)*t k) := by
  simp only [wordPhase,extendPhase,mul_zpow,prod_mul_distrib]
  change wordPhase (z j) w * wordPhase (auxPhase c s t) w = _
  rw [aux_word]
  rfl

/-- Finite independent auxiliary choices have exact full complex word
moments, not merely approximate or real-part moment cancellation. -/
theorem finite_extension (z : J→X→Circle) (q : J→ℝ)
    (hq : ∀ j,0≤q j) (hqm : ∑ j,q j=1) (c : X→K→ℂ) (w : I→X→ℤ) :
    ∃ (s : ℝ) (n : ℕ) (τ : Fin n×Fin 2→ℝ) (r : Fin n×Fin 2→ℝ),
      (∀ a : J×(K→Fin n×Fin 2), 0≤q a.1 * ∏ k,r (a.2 k)) ∧
      (∑ a : J×(K→Fin n×Fin 2), q a.1 * ∏ k,r (a.2 k))=1 ∧
      ∀ i,(∑ a : J×(K→Fin n×Fin 2),
        ((q a.1 * ∏ k,r (a.2 k):ℝ):ℂ)*
        (wordPhase (extendPhase z c s (fun k=>τ (a.2 k)) a.1) (w i):ℂ)) =
        if ∀ k,charge c (w i) k=0 then ∑ j,(q j:ℂ)*(wordPhase (z j) (w i):ℂ) else 0 := by
  classical
  obtain ⟨s,n,τ,r,hr,hrm,he⟩ := finite_vector_haar (fun i=>charge c (w i))
  have hmass : ∑ a : K→Fin n×Fin 2, ∏ k,r (a k)=1 := by
    rw [← Fintype.prod_sum (fun (_ : K) a=>r a)]
    simp [hrm]
  refine ⟨s,n,τ,r,fun a=>mul_nonneg (hq a.1) (prod_nonneg (fun k _=>hr (a.2 k))),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,hmass,mul_one,hqm]
  · intro i
    have hcast (a : K→Fin n×Fin 2) :
        ((∏ k,Circle.exp (plane s (charge c (w i) k)*τ (a k)) : Circle):ℂ)=
          ∏ k,(Circle.exp (plane s (charge c (w i) k)*τ (a k)):ℂ) := by
      exact map_prod Circle.coeHom _ _
    rw [Fintype.sum_prod_type]
    simp_rw [extend_word,Circle.coe_mul,hcast,Complex.ofReal_mul]
    have hf (j : J) :
        (∑ a : K→Fin n×Fin 2,
        (q j:ℂ)*((∏ k,r (a k):ℝ):ℂ)*
        ((wordPhase (z j) (w i):ℂ)* ∏ k,(Circle.exp (plane s (charge c (w i) k)*τ (a k)):ℂ))) =
        ((q j:ℂ)*(wordPhase (z j) (w i):ℂ))*
          (∑ a : K→Fin n×Fin 2, ((∏ k,r (a k):ℝ):ℂ)*
            ∏ k,(Circle.exp (plane s (charge c (w i) k)*τ (a k)):ℂ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    simp_rw [hf,he i]
    split_ifs <;> simp

#print axioms aux_word
#print axioms extend_word
#print axioms finite_extension
end CyclePilotAuxiliaryWordMoments
