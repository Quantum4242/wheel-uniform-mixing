import CyclePilotExceptionRowTransfer
import CyclePilotSixthOrbitLabels

/-! Uniform nonzero scaling of the new prime coordinate. Each phase
is still legal on the actual cycle. A single scalar twirl averages
the overlap and midpoint for every displacement. -/
noncomputable section
namespace CyclePilotExceptionTwirl
open scoped BigOperators ComplexConjugate
open Finset CyclePilotPrimeIntroCRT CyclePilotExceptionOverlap CyclePilotExceptionRowTransfer
open CyclePilotPhaseCriterion CyclePilotCorrelation CyclePilotCharacterWindow CyclePilotWordExpectation
open CyclePilotProjection CyclePilotSixthCertificate CyclePilotAxis
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]
variable [Fact p.Prime] {A : Type} [Fintype A]

def liftUnit (hc : m.Coprime p) (u : Nonzero (p:=p)) : UnitIndex (m*p) where
  val := (crt hc).symm (1,u.val)
  inv := (crt hc).symm (1,u.val⁻¹)
  val_inv := by
    apply (crt hc).injective
    simp [u.property]
  inv_val := by
    apply (crt hc).injective
    simp [u.property]

theorem lift_coordinates (hc : m.Coprime p) (u : Nonzero (p:=p)) (h : ZMod (m*p)) :
    crt hc ((liftUnit hc u : ZMod (m*p))*h)=((crt hc h).1,u.val*(crt hc h).2) := by
  rw [map_mul]
  change (crt hc ((crt hc).symm (1,u.val)))*crt hc h=_
  rw [RingEquiv.apply_symm_apply]
  exact Prod.ext (one_mul _) rfl

theorem unit_legal {N : ℕ} [NeZero N] (hn : 1<N) (ho : Odd N)
    (z : ZMod N→Circle) (hz : legal lam z) (hr : ∀x,z (-x)=z x)
    (u : UnitIndex N) : legal lam (fun x=>z ((u:ZMod N)*x)) := by
  let f := fun x : ZMod N=>Additive.ofMul (z ((u:ZMod N)*x))
  have hrel (v : ZMod N→ℤ) (hv : ∑ j,(v j:ℂ)*CyclePilotFourier.eigenvalue j=0) :
      pair v f=0 := by
    apply (real_relation_all_orders_iff hn f).2 ⟨?_,?_,?_⟩ v hv
    · intro x
      simp [f,mul_neg,hr]
    · intro r hp hd j
      exact unit_fibre_zero (fun x=>Additive.ofMul (z x)) (legal_harmonic hn z hz) u r hp hd j
    · intro x hx
      exact False.elim (odd_eigenvalue_ne_zero ho x hx)
  intro v hv
  have he : ∑ j,(v j:ℂ)*CyclePilotFourier.eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    exact_mod_cast hv
  have h := hrel v he
  have ht := congrArg Additive.toMul h
  have hg : (tag f v).toMul=1 := ht
  rw [tag_phase] at hg
  exact hg

theorem unit_row (F : ZMod (m*p)→ZMod (m*p)→ℂ)
    (u : UnitIndex (m*p)) (h : ZMod (m*p)) :
    (∑ x,F ((u:ZMod (m*p))*(x+h)) ((u:ZMod (m*p))*x))=
      ∑ x,F (x+(u:ZMod (m*p))*h) x := by
  apply Fintype.sum_equiv u.mulLeft
  intro x
  change F ((u:ZMod (m*p))*(x+h)) ((u:ZMod (m*p))*x)=_
  rw [mul_add]
  rfl

def twirlPhase (hc : m.Coprime p) (Z : A→ZMod (m*p)→Circle)
    (a : A×Nonzero (p:=p)) (x : ZMod (m*p)) : Circle :=
  Z a.1 ((liftUnit hc a.2:ZMod (m*p))*x)

def twirlWeight (Q : A→ℝ) (a : A×Nonzero (p:=p)) : ℝ :=
  Q a.1/Fintype.card (Nonzero (p:=p))

theorem card_nonzero : Fintype.card (Nonzero (p:=p))=p-1 := by
  rw [Fintype.card_subtype_compl]
  simp [ZMod.card]

theorem twirl_mass (Q : A→ℝ) (hQ : ∑ a,Q a=1) :
    ∑ a : A×Nonzero (p:=p),twirlWeight Q a=1 := by
  have hC : (Fintype.card (Nonzero (p:=p)):ℝ)≠0 := by
    haveI : Nonempty (Nonzero (p:=p)) := ⟨⟨1,one_ne_zero⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp only [twirlWeight,sum_const,card_univ,nsmul_eq_mul]
  simp_rw [mul_div_cancel₀ _ hC]
  exact hQ

theorem twirl_moment (hc : m.Coprime p) (Z : A→ZMod (m*p)→Circle) (Q:A→ℝ)
    (F : Circle→Circle→ℂ) (h : ZMod (m*p)) :
    (∑ a : A×Nonzero (p:=p),(twirlWeight Q a:ℂ)*
      ∑ x,F (twirlPhase hc Z a (x+h)) (twirlPhase hc Z a x))=
    (∑ u : Nonzero (p:=p),∑ a,(Q a:ℂ)*∑ x,
      F (Z a (x+(liftUnit hc u:ZMod (m*p))*h)) (Z a x))/
      Fintype.card (Nonzero (p:=p)) := by
  rw [Fintype.sum_prod_type,sum_comm]
  unfold twirlWeight twirlPhase
  simp only [Prod.fst,Prod.snd]
  have hrow (a : A) (u : Nonzero (p:=p)) :=
    unit_row (fun x y=>F (Z a x) (Z a y)) (liftUnit hc u) h
  simp_rw [hrow,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,← Finset.sum_div]

theorem twirl_power (hc : m.Coprime p) (Z:A→ZMod (m*p)→Circle) (Q:A→ℝ)
    (x : ZMod (m*p)) (hx : (crt hc x).2=0) (k : ℤ)
    (hk : ∑ a,(Q a:ℂ)*((Z a x)^k:Circle)=0) :
    ∑ a : A×Nonzero (p:=p),(twirlWeight Q a:ℂ)*((twirlPhase hc Z a x)^k:Circle)=0 := by
  have he (u : Nonzero (p:=p)) : (liftUnit hc u:ZMod (m*p))*x=x := by
    apply (crt hc).injective
    rw [lift_coordinates,hx,mul_zero]
    exact Prod.ext rfl hx.symm
  simp_rw [twirlPhase,he,twirlWeight,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div]
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro u _
  rw [← Finset.sum_div,hk,zero_div]

#print axioms lift_coordinates
#print axioms unit_legal
#print axioms unit_row
#print axioms twirl_moment
#print axioms twirl_power
end CyclePilotExceptionTwirl
