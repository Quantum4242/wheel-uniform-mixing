import CyclePilotBalancedNegative
import CyclePilotExceptionRowTransfer
import CyclePilotCoreHasMargin

/-! The constant-column introduction does not require a distinguished
order-three moment when the old half-order is coprime to three. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open scoped ComplexConjugate
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin CyclePilotPrimeIntroCRT
open CyclePilotCoreRowLaw CyclePilotExceptionRowTransfer CyclePilotExceptionFilteredMoments
variable {m p : ℕ} [NeZero m] [NeZero p] {J : Type} [Fintype J] {δ : ℝ}

private def constantRowsEmpty (hm : 1<m) (ho : Odd m)
    (hp : p.Prime) (hp11 : 11≤p) (hc : m.Coprime p)
    (L : FiniteMarginLaw m J δ ∅) (hr : ∀ a i,p • Additive.ofMul (L.phase a i)=0) :
    RowLaw (m*p) J (fun h=>if (crt hc h).1=0 then (p:ℝ)*m else -((p:ℝ)*δ)) ∅ := by
  let Z (a : J) (x : ZMod (m*p)) := L.phase a (crt hc x).1
  refine ⟨L.weight,Z,L.nonneg,L.mass,?_,?_,?_,?_,?_⟩
  · intro a
    exact column_array_legal hm hp (ho.mul (hp.odd_of_ne_two (by omega))) hc
      (fun i _=>Additive.ofMul (L.phase a i)) (fun i _=>by rw [L.reflect])
      (fun _=>legal_harmonic hm _ (L.legal a)) (fun i=>by simp [ZMod.card,hr])
  · intro a i
    simp [Z,L.reflect]
  · intro h _
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    change (∑ x, baseD L.phase L.weight (crt hc (x+h)).1 (crt hc x).1)=_
    rw [crt_row hc (fun x y=>baseD L.phase L.weight x.1 y.1) h]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum,base_diff]
    split <;> push_cast <;> ring
  · intro h
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    change (∑ x, baseS L.phase L.weight (crt hc (x+h)).1 (crt hc x).1)=_
    rw [crt_row hc (fun x y=>baseS L.phase L.weight x.1 y.1) h]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum,base_sum,mul_zero]
  · simp

theorem initial_grid_empty (hm : 15≤m) (ho : Odd m)
    (hp : p.Prime) (he : p=11 ∨ p=13) (hc : m.Coprime p)
    (L : FiniteMarginLaw m J δ ∅) (hr : ∀ a i,p • Additive.ofMul (L.phase a i)=0)
    (hδ : 2/5≤δ) :
    HasMargin (m*p) (1/3) ∅ := by
  let : Fact p.Prime := ⟨hp⟩
  have hm' : (15:ℝ)≤m := by exact_mod_cast hm
  have hp' : (11:ℝ)≤p := by exact_mod_cast (show 11≤p by omega)
  have hδ' : 0<δ := by linarith
  have ha : 0<(p:ℝ)*((m:ℝ)-1)/((p:ℝ)-1) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨n,⟨B⟩⟩ := CyclePilotBalancedNegative.balanced_negative
    (by omega : 1<m) ho (by omega : 11≤p) hc ∅ (by simp)
  obtain ⟨D⟩ := balance (fun h=>(crt hc h).1=0) ((p:ℝ)*δ) ((p:ℝ)*m) _
    (by positivity) ha (by positivity)
    (constantRowsEmpty (by omega) ho hp (by omega) hc L hr) B
  apply HasMargin.retarget (HasMargin.ofLaw D) (ho.mul (hp.odd_of_ne_two (by omega)))
    (by simp) _ (by norm_num)
  have hpp : 0<(p:ℝ)-1 := by linarith
  have hh : 0<(p:ℝ)*((m:ℝ)-1)/((p:ℝ)-1)+p*m+p*δ := by positivity
  apply (le_div_iff₀ hh).mpr
  rcases he with rfl|rfl <;> norm_num <;> nlinarith

#print axioms initial_grid_empty
end CyclePilotCoreEnvelope
