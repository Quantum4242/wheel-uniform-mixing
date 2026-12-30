import CyclePilotRootAuxiliaryHaar
import CyclePilotOddChargeSeparation

/-! Exact full-root first, ordinary and anomalous moments.
Only distinctness and absence of opposite odd roots are needed. -/
noncomputable section
namespace CyclePilotExcessPool
open scoped BigOperators ComplexConjugate
open Finset CyclePilotRootAuxiliaryHaar CyclePilotOddChargeSeparation
open CyclePilotPrimeIntroCRT CyclePilotFourier
variable {N : ℕ} [NeZero N]

structure RootHaar (N : ℕ) [NeZero N] (J : Type*) [Fintype J] where
  weight : J→ℝ
  phase : J→ZMod N→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  harmonic : ∀ a,Harmonic (fun i=>Additive.ofMul (phase a i))
  first : ∀ i,∑ a,(weight a:ℂ)*(phase a i:ℂ)=0
  ordinary : ∀ i j,∑ a,(weight a:ℂ)*(phase a i:ℂ)*conj (phase a j:ℂ)=if i=j then 1 else 0
  anomalous : ∀ i j,∑ a,(weight a:ℂ)*(phase a i:ℂ)*(phase a j:ℂ)=0

theorem rootHaar_exists (ho : Odd N) :
    ∃ n : ℕ,Nonempty (RootHaar N (Fin n×Fin 2)) := by
  classical
  let I := (ZMod N) ⊕ (ZMod N×ZMod N×Fin 2)
  let c : I→ℂ := fun i=>match i with
    | Sum.inl x => χ x
    | Sum.inr (x,y,b) => if b=0 then χ x-χ y else χ x+χ y
  obtain ⟨s,n,τ,q,hq,hqm,hav⟩ := finite_plane_haar c
  let z (a : Fin n×Fin 2) (i : ZMod N) := Circle.exp (plane s (χ i)*τ a)
  refine ⟨n,⟨{
    weight:=q,phase:=z,nonneg:=hq,mass:=hqm,
    harmonic:=fun a=>aux_harmonic s (τ a),
    first:=?_,ordinary:=?_,anomalous:=?_
  }⟩⟩
  · intro i
    simpa [z,c,root_ne_zero] using hav (Sum.inl i)
  · intro i j
    have he (a : Fin n×Fin 2) : (z a i:ℂ)*conj (z a j:ℂ)=
        (Circle.exp (plane s (χ i-χ j)*τ a):ℂ) := by
      rw [←Circle.coe_inv_eq_conj,←Circle.coe_mul]
      unfold z
      rw [←Circle.exp_neg,←Circle.exp_add]
      congr 2
      simp [plane,Complex.sub_re,Complex.sub_im]
      ring
    have hc : χ i-χ j=0 ↔ i=j := by rw [sub_eq_zero]; exact ZMod.injective_stdAddChar.eq_iff
    simp_rw [mul_assoc,he]
    simpa [c,hc] using hav (Sum.inr (i,j,(0:Fin 2)))
  · intro i j
    have he (a : Fin n×Fin 2) : (z a i:ℂ)*(z a j:ℂ)=
        (Circle.exp (plane s (χ i+χ j)*τ a):ℂ) := by
      rw [←Circle.coe_mul]
      unfold z
      rw [←Circle.exp_add]
      congr 2
      simp [plane,Complex.add_re,Complex.add_im]
      ring
    simp_rw [mul_assoc,he]
    simpa [c,show (1:Fin 2)≠0 by decide,root_add_ne_zero ho] using hav (Sum.inr (i,j,(1:Fin 2)))

#print axioms rootHaar_exists
end CyclePilotExcessPool
