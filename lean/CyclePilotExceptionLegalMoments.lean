import CyclePilotExceptionLayout
import CyclePilotAuxiliaryWordMoments
import CyclePilotExceptionCharges

/-! Actual lawful finite phase extension of a base odd cycle via an
exception layout, with exact cancellation of every selected word
whose auxiliary charge is nonzero. -/
noncomputable section
namespace CyclePilotExceptionLegalMoments
open scoped BigOperators
open Finset CyclePilotExceptionLayout CyclePilotPrimeIntroCRT CyclePilotRootAuxiliaryHaar
open CyclePilotAuxiliaryWordMoments CyclePilotWordPhaseAlgebra CyclePilotPhaseCriterion
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]
variable {R K J I : Type} [Fintype R] [Fintype K] [DecidableEq K] [Fintype J] [Fintype I]

private theorem form_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] (F : A→+B)
    (g : ZMod m→A) (v : K→ZMod m→A) (i : ZMod m) (b : Column R K) :
    F (form g v i b)=form (fun x=>F (g x)) (fun k x=>F (v k x)) i b := by
  rcases b with (u|⟨k,b⟩)|r
  · simp [form,map_sum,map_add,map_sub,map_neg,map_nsmul]
  · by_cases h:b=0 <;> simp [form,h]
  · rfl

private theorem form_split {A : Type*} [AddCommGroup A]
    (g : ZMod m→A) (v : K→ZMod m→A) (i : ZMod m) (b : Column R K) :
    form g v i b=form g (fun _ _=>0) i b+form (fun _=>0) v i b := by
  rcases b with (u|⟨k,b⟩)|r
  · simp [form,sub_eq_add_neg]
  · by_cases h:b=0 <;> simp [form,h]
  · simp [form]

def charMap (s : ℝ) (t : K→ℝ) : (K→ℂ) →+ Additive Circle where
  toFun c := Additive.ofMul (∏ k,Circle.exp (plane s (c k)*t k))
  map_zero' := by simp [plane,Circle.exp_zero]
  map_add' c d := by
    apply Additive.toMul.injective
    change (∏ k,Circle.exp (plane s (c k+d k)*t k))=
      (∏ k,Circle.exp (plane s (c k)*t k))*(∏ k,Circle.exp (plane s (d k)*t k))
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    rw [← Circle.exp_add]
    congr 1
    simp [plane,Complex.add_re,Complex.add_im]
    ring

theorem char_ordinary (s : ℝ) (t : K→ℝ) (k : K) (i : ZMod m) :
    charMap s t (CyclePilotExceptionCharges.ordinary k i)=aux s (t k) i := by
  apply Additive.toMul.injective
  change (∏ l,Circle.exp (plane s (CyclePilotExceptionCharges.ordinary k i l)*t l))=
    Circle.exp (plane s (CyclePilotFourier.χ i)*t k)
  rw [Finset.prod_eq_single k]
  · simp [CyclePilotExceptionCharges.ordinary]
  · intro l _ hl
    simp [CyclePilotExceptionCharges.ordinary,hl,plane,Circle.exp_zero]
  · simp

def baseArray (hc : m.Coprime p) (L : Layout p R K) (z : J→ZMod m→Circle)
    (j : J) (x : ZMod (m*p)) : Circle :=
  (form (fun i=>Additive.ofMul (z j i)) (fun _ _=>0) (crt hc x).1 (L.coord.symm (crt hc x).2)).toMul

def charges (hc : m.Coprime p) (L : Layout p R K) (x : ZMod (m*p)) : K→ℂ :=
  form (fun _=>0) CyclePilotExceptionCharges.ordinary (crt hc x).1 (L.coord.symm (crt hc x).2)

theorem extension_legal (hm : 1<m) (hp : p.Prime) (ho : Odd (m*p)) (hc : m.Coprime p)
    (L : Layout p R K) (z : J→ZMod m→Circle)
    (hz : ∀ j,legal CyclePilotCorrelation.lam (z j)) (hr : ∀ j i,z j (-i)=z j i)
    (s : ℝ) (t : K→ℝ) (j : J) :
    legal CyclePilotCorrelation.lam (extendPhase (baseArray hc L z) (charges hc L) s t j) := by
  let g (i : ZMod m) := Additive.ofMul (z j i)
  let v (k : K) (i : ZMod m) := aux s (t k) i
  have hs := actual_sound hm hp ho hc L g v (fun i=>congrArg Additive.ofMul (hr j i))
    (legal_harmonic hm (z j) (hz j)) (fun k=>aux_harmonic s (t k))
  have hphase (x : ZMod (m*p)) :
      extendPhase (baseArray hc L z) (charges hc L) s t j x=
        (form g v (crt hc x).1 (L.coord.symm (crt hc x).2)).toMul := by
    unfold extendPhase baseArray charges auxPhase
    change (form g (fun _ _=>0) _ _).toMul *
      (charMap s t (form (fun _=>0) CyclePilotExceptionCharges.ordinary _ _)).toMul = _
    rw [form_map]
    simp_rw [map_zero,char_ordinary]
    change (form g (fun _ _=>0) _ _+form (fun _=>0) v _ _).toMul=_
    rw [← form_split]
  intro w hw
  have h := hs w hw
  have ht := congrArg Additive.toMul h
  simp_rw [hphase]
  let phase : ZMod (m*p)→Circle := fun x=>(form g v (crt hc x).1 (L.coord.symm (crt hc x).2)).toMul
  have hh : (CyclePilotCharacterWindow.tag (fun x=>Additive.ofMul (phase x)) w).toMul=1 := ht
  rw [CyclePilotWordExpectation.tag_phase] at hh
  exact hh

/-- One finite ensemble realizes the compensated legal row phases and all
selected word equations in one step. Subsequent work only needs to identify
zero charge words and compute their ordinary base moments. -/
theorem legal_extension_moments (hm : 1<m) (hp : p.Prime) (ho : Odd (m*p)) (hc : m.Coprime p)
    (L : Layout p R K) (z : J→ZMod m→Circle) (q : J→ℝ) (hq : ∀ j,0≤q j) (hqm : ∑ j,q j=1)
    (hz : ∀ j,legal CyclePilotCorrelation.lam (z j)) (hr : ∀ j i,z j (-i)=z j i)
    (w : I→ZMod (m*p)→ℤ) :
    ∃ (n : ℕ) (Z : J×(K→Fin n×Fin 2)→ZMod (m*p)→Circle) (Q : J×(K→Fin n×Fin 2)→ℝ),
      (∀ a,0≤Q a) ∧ (∑ a,Q a=1) ∧ (∀ a,legal CyclePilotCorrelation.lam (Z a)) ∧
      ∀ i, (∑ a,(Q a:ℂ)*(wordPhase (Z a) (w i):ℂ))=
        if ∀ k,charge (charges hc L) (w i) k=0 then
          ∑ j,(q j:ℂ)*(wordPhase (baseArray hc L z j) (w i):ℂ) else 0 := by
  classical
  obtain ⟨s,n,τ,r,hqr,hqrm,h⟩ := finite_extension (baseArray hc L z) q hq hqm (charges hc L) w
  exact ⟨n,fun a=>extendPhase (baseArray hc L z) (charges hc L) s (fun k=>τ (a.2 k)) a.1,
    fun a=>q a.1*∏ k,r (a.2 k),hqr,hqrm,
    fun a=>extension_legal hm hp ho hc L z hz hr s (fun k=>τ (a.2 k)) a.1,h⟩

#print axioms char_ordinary
#print axioms extension_legal
#print axioms legal_extension_moments
end CyclePilotExceptionLegalMoments

