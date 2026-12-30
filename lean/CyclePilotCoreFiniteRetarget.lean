import CyclePilotFiniteComplexHaar
import CyclePilotCoreMarginLaw

/-! No measure-theoretic Haar object is required to retarget a margin
when only a finite prescribed list of distinguished moments is needed. -/
noncomputable section
namespace CyclePilotCoreFiniteRetarget
open scoped BigOperators ComplexConjugate
open Finset CyclePilotCorrelation CyclePilotPhaseCriterion
open CyclePilotOddGapCount CyclePilotTwiceOddHaar CyclePilotFiniteComplexHaar
open CyclePilotCoreMargin
variable {m : ℕ} [NeZero m] [NeZero (2*m)]

structure FiniteMarginLaw (m : ℕ) [NeZero m] (J : Type) [Fintype J]
    (δ : ℝ) (powers : Finset ℤ) where
  weight : J→ℝ
  phase : J→ZMod m→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  legal : ∀ a,legal lam (phase a)
  reflect : ∀ a j,phase a (-j)=phase a j
  difference : ∀ h : ZMod m,h≠0 →
    (∑ a,(weight a:ℂ)*∑ j,(phase a (j+h):ℂ)*conj (phase a j:ℂ))=-(δ:ℂ)
  anomalous : ∀ h : ZMod m,
    (∑ a,(weight a:ℂ)*∑ j,(phase a (j+h):ℂ)*(phase a j:ℂ))=0
  distinguished : ∀ k ∈ powers,
    (∑ a,(weight a:ℂ)*((phase a ((m/3:ℕ):ZMod m)^k : Circle):ℂ))=0

def ofCore {J : Type} [Fintype J] {δ : ℝ} {q : ℕ} (L : CoreMarginLaw m J δ q)
    (powers : Finset ℤ) (h : ∀ k∈powers, ¬(q:ℤ)∣k) : FiniteMarginLaw m J δ powers :=
  ⟨L.weight,L.phase,L.nonneg,L.mass,L.legal,L.reflect,L.difference,L.anomalous,
    fun k hk => L.distinguished k (h k hk)⟩

private theorem phase_diff (t : ℝ) (x y : ZMod m) :
    (timePhase lam t x:ℂ)*conj (timePhase lam t y:ℂ) =
      (Circle.exp ((lam x-lam y)*t):ℂ) := by
  rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
  unfold timePhase
  rw [← Circle.exp_neg,← Circle.exp_add]
  congr 2
  ring

private theorem phase_sum (t : ℝ) (x y : ZMod m) :
    (timePhase lam t x:ℂ)*(timePhase lam t y:ℂ) =
      (Circle.exp ((lam x+lam y)*t):ℂ) := by
  rw [← Circle.coe_mul]
  unfold timePhase
  rw [← Circle.exp_add]
  congr 2
  ring

private theorem phase_power (t : ℝ) (j : ZMod m) (k : ℤ) :
    ((timePhase lam t j)^k:Circle) = Circle.exp (((k:ℝ)*lam j)*t) := by
  unfold timePhase
  rw [← Circle.exp_intCast_mul]
  congr 1
  ring

/-- A reference law has D_h=1,S_h=0 and exactly zero specified nonzero
distinguished moments, with finite legal unit-phase atoms. -/
theorem finite_reference (hm : Odd m) (powers : Finset ℤ) (hp : ∀ k∈powers,k≠0) :
    ∃ n : ℕ, Nonempty (FiniteMarginLaw m (Fin n×Fin 2) (-1) powers) := by
  classical
  let I := (ZMod m×ZMod m×Fin 2) ⊕ (↥powers)
  let ω : I→ℝ := fun i => match i with
    | Sum.inl (x,y,b) => if b=0 then lam x-lam y else lam x+lam y
    | Sum.inr k => (k.val:ℝ)*lam ((m/3:ℕ):ZMod m)
  obtain ⟨n,τ,q,hq,hqm,havg⟩ := finite_exp_haar ω
  refine ⟨n,⟨⟨q,fun a=>timePhase lam (τ a),hq,hqm,fun a=>timePhase_legal lam _,
    fun a j=>by simp [timePhase,lam_neg],?_,?_,?_⟩⟩⟩
  · intro h hh
    simp_rw [mul_sum,phase_diff]
    rw [sum_comm]
    have he (j : ZMod m) :
        ∑ a,(q a:ℂ)*(Circle.exp ((lam (j+h)-lam j)*τ a):ℂ) =
          if lam (j+h)=lam j then (1:ℂ) else 0 := by
      simpa [ω,sub_eq_zero] using havg (Sum.inl (j+h,j,(0:Fin 2)))
    simp_rw [he]
    obtain ⟨j,hj,huniq⟩ := unique_equal_gap hm h hh
    rw [Finset.sum_eq_single j (fun b _ hb=>if_neg (fun he=>hb (huniq b he))) (by simp)]
    simp [hj]
  · intro h
    simp_rw [mul_sum,phase_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    have he := havg (Sum.inl (j+h,j,(1:Fin 2)))
    simpa [ω,show (1:Fin 2)≠0 by decide, odd_lam_add_ne_zero hm] using he
  · intro k hk
    simp_rw [phase_power]
    have he := havg (Sum.inr ⟨k,hk⟩)
    have hnon : lam ((m/3:ℕ):ZMod m)≠0 := by
      intro h
      exact odd_lam_add_ne_zero hm _ _ (by rw [h,zero_add])
    have hkR : (k:ℝ)≠0 := by exact_mod_cast hp k hk
    simpa [ω,mul_ne_zero hkR hnon] using he

#print axioms finite_reference
end CyclePilotCoreFiniteRetarget
