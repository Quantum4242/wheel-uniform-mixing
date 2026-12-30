import CyclePilotExceptionFilteredMoments
import CyclePilotExceptionLegalMoments

/-! A single normalized finite legal phase ensemble realizes all filtered
ordinary and anomalous pairs, together with selected nonzero powers at
any point on the compensating central column. -/
noncomputable section
namespace CyclePilotExceptionPhysicalPairs
open scoped BigOperators ComplexConjugate
open Finset CyclePilotExceptionLayout CyclePilotExceptionGrid
open CyclePilotExceptionLegalMoments CyclePilotExceptionFilteredMoments CyclePilotExceptionRowFormula
open CyclePilotPrimeIntroCRT CyclePilotAuxiliaryWordMoments CyclePilotAuxiliaryPairMoments
open CyclePilotPhaseCriterion CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotExceptionGridCharges
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (2*m)] [NeZero (m*p)]
variable {R K J : Type} [Fintype R] [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]

omit [NeZero (2*m)] [NeZero (m*p)] [Nonempty K] [Fintype J] in
theorem extension_reflect (hc : m.Coprime p) (L : Layout p R K)
    (z : J→ZMod m→Circle) (hr : ∀ a i,z a (-i)=z a i)
    (s : ℝ) (t : K→ℝ) (a : J) (x : ZMod (m*p)) :
    extendPhase (baseArray hc L z) (charges hc L) s t a (-x)=
      extendPhase (baseArray hc L z) (charges hc L) s t a x := by
  have hb : baseArray hc L z a (-x)=baseArray hc L z a x := by
    change bphase L (z a) (crt hc (-x)).1 (crt hc (-x)).2 = _
    rw [map_neg]
    exact bphase_reflect L (z a) (hr a) _ _
  have hC : charges hc L (-x)=charges hc L x := by
    change cphase L (crt hc (-x)).1 (crt hc (-x)).2 = _
    rw [map_neg]
    exact cphase_reflect L _ _
  simp [extendPhase,auxPhase,hb,hC]

omit [NeZero (m*p)] in
theorem central_charge_nonzero (hm : Odd m) (hc : m.Coprime p)
    (L : Layout p R K) (x : ZMod (m*p)) (hx : (crt hc x).2=0) :
    charges hc L x ≠ 0 := by
  change cphase L (crt hc x).1 (crt hc x).2 ≠ 0
  rw [hx,← L.center_zero,cphase_center]
  exact CyclePilotExceptionCharges.center_ne_zero hm _

omit [NeZero (m*p)] [Nonempty K] in
/-- A central-to-ordinary collision forces the auxiliary index type
to have only one element, and requires a ternary factor. This isolates the exceptional selected power. -/
theorem special_singleton (hm : Odd m) (L : Layout p R K) (x y : ZMod m×ZMod p)
    (he : cphase L x.1 x.2=cphase L y.1 y.2) (hs : Special L x y) :
    3∣m ∧ (∃ k : K,∀ l : K,l=k) := by
  have haux (i j : ZMod m) (b : ZMod p) (hb : b≠0) (hR : b∉regSet L)
      (he : cphase L i b=cphase L j 0) : 3∣m ∧ (∃ k : K,∀ l : K,l=k) := by
    obtain ⟨c,rfl⟩ := L.coord.surjective b
    rcases c with (u|⟨k,a⟩)|r
    · cases u; exact False.elim (hb L.center_zero)
    · rw [cphase_ordinary,← L.center_zero,cphase_center] at he
      have h := CyclePilotExceptionCharges.ordinary_eq_center hm k _ _ he
      exact ⟨h.2.2.1,k,h.1⟩
    · exact False.elim (hR ((mem_reg L _).2 ⟨r,rfl⟩))
  rcases hs with ⟨hx,hy,hyR,_,_⟩|⟨hy,hx,hxR,_,_⟩
  · rw [hx] at he
    exact haux y.1 x.1 y.2 hy hyR he.symm
  · rw [hy] at he
    exact haux x.1 y.1 x.2 hx hxR he

omit [NeZero (m*p)] in
theorem filtered_difference_optional (hm:Odd m) (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ)
    (hqm:∑ a,q a=1) (hr : ∀ a i,z a (-i)=z a i)
    (hpow : (3∣m ∧ (∃ k : K,∀ l : K,l=k)) →
      ∑ a,(q a:ℂ)*((z a ((m/3:ℕ):ZMod m))^(Fintype.card R:ℤ):Circle)=0)
    (x y:ZMod m×ZMod p) :
    (if cphase L x.1 x.2=cphase L y.1 y.2 then gridD L z q x y else 0)=
      differenceTarget (regSet L) (baseD z q) x y := by
  classical
  by_cases h : 3∣m ∧ (∃ k : K,∀ l : K,l=k)
  · exact filtered_difference hm L z q hqm hr (hpow h) x y
  unfold differenceTarget
  by_cases hR:x.2∈regSet L ∧ y.2∈regSet L
  · obtain ⟨r,hrx⟩ := (mem_reg L _).mp hR.1
    obtain ⟨s,hry⟩ := (mem_reg L _).mp hR.2
    rw [ite_eq_left hR,hrx,hry,cphase_regular,cphase_regular,ite_eq_left rfl]
    unfold gridD baseD
    simp_rw [hrx,hry,bphase_regular]
  · rw [ite_eq_right hR]
    by_cases he:x=y ∨ x= -y
    · have hc : cphase L x.1 x.2=cphase L y.1 y.2 := by
        rcases he with h|h
        · rw [h]
        · rw [h]; exact cphase_reflect L _ _
      rw [ite_eq_left he,ite_eq_left hc,gridD_equal L z q hqm hr x y he]
    · rw [ite_eq_right he]
      by_cases hc:cphase L x.1 x.2=cphase L y.1 y.2
      · rcases charge_equal_cases hm L x y hc with h'|h'|h'|h'
        · exact False.elim (hR h')
        · exact False.elim (he (Or.inl h'))
        · exact False.elim (he (Or.inr h'))
        · exact False.elim (h (special_singleton hm L x y hc h'))
      · rw [ite_eq_right hc]

theorem legal_filtered_pairs (hm : 1<m) (hom:Odd m) (hp : p.Prime)
    (ho : Odd (m*p)) (hc : m.Coprime p)
    (L : Layout p R K) (z : J→ZMod m→Circle) (q : J→ℝ)
    (hq : ∀ a,0≤q a) (hqm : ∑ a,q a=1) (hz : ∀ a,legal lam (z a))
    (hr : ∀ a i,z a (-i)=z a i)
    (hpow : (3∣m ∧ (∃ k : K,∀ l : K,l=k)) →
      ∑ a,(q a:ℂ)*((z a ((m/3:ℕ):ZMod m))^(Fintype.card R:ℤ):Circle)=0)
    (P : Finset ℤ) (hP : ∀ k∈P,k≠0) (x0 : ZMod (m*p)) (hx0 : (crt hc x0).2=0) :
    ∃ (n : ℕ) (Z : J×(K→Fin n×Fin 2)→ZMod (m*p)→Circle)
      (Q : J×(K→Fin n×Fin 2)→ℝ),
      (∀ a,0≤Q a) ∧ (∑ a,Q a=1) ∧ (∀ a,legal lam (Z a)) ∧
      (∀ a x,Z a (-x)=Z a x) ∧
      (∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*conj (Z a y:ℂ))=
        differenceTarget (regSet L) (baseD z q) (crt hc x) (crt hc y)) ∧
      (∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*(Z a y:ℂ))=
        sumTarget (regSet L) (baseS z q) (crt hc x) (crt hc y)) ∧
      (∀ k∈P,(∑ a,(Q a:ℂ)*((Z a x0)^k:Circle))=0) := by
  classical
  obtain ⟨s,n,τ,r,hqr,hqrm,h⟩ := finite_extension (baseArray hc L z) q hq hqm (charges hc L) (tests P x0)
  let Z := fun a : J×(K→Fin n×Fin 2)=>extendPhase (baseArray hc L z) (charges hc L) s (fun k=>τ (a.2 k)) a.1
  let Q := fun a : J×(K→Fin n×Fin 2)=>q a.1*∏ k,r (a.2 k)
  obtain ⟨hD,hS,hpow'⟩ := read_pairs Z Q (baseArray hc L z) q (charges hc L) P x0 h
  refine ⟨n,Z,Q,hqr,hqrm,fun a=>extension_legal hm hp ho hc L z hz hr s _ a.1,
    fun a x=>extension_reflect hc L z hr s _ a.1 x,?_,?_,?_⟩
  · intro x y
    rw [hD]
    exact filtered_difference_optional hom L z q hqm hr hpow (crt hc x) (crt hc y)
  · intro x y
    rw [hS]
    exact filtered_sum hom L z q (crt hc x) (crt hc y)
  · intro k hk
    rw [hpow' k hk,ite_eq_right]
    intro hh
    apply central_charge_nonzero hom hc L x0 hx0
    funext l
    have hn : (k:ℂ)≠0 := by exact_mod_cast hP k hk
    exact (mul_eq_zero.mp (hh l)).resolve_left hn

#print axioms extension_reflect
#print axioms filtered_difference_optional
#print axioms legal_filtered_pairs
end CyclePilotExceptionPhysicalPairs
