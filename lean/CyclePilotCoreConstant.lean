import CyclePilotCorePrimeStart
import CyclePilotCoreScalarCertificate

/-! Constant columns for the initial 11 or 13. Only this introduction
needs the pointwise p-th root property of the prime-grid seed. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open scoped ComplexConjugate
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin CyclePilotPrimeIntroCRT
open CyclePilotCoreRowLaw CyclePilotExceptionRowTransfer CyclePilotExceptionFilteredMoments
variable {m p : ℕ} [NeZero m] [NeZero p] {J : Type} [Fintype J] {δ : ℝ}

theorem root_order (z : ZMod p) : p • Additive.ofMul (ZMod.toCircle z) = 0 := by
  apply Additive.toMul.injective
  change (ZMod.toCircle z)^p=1
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

private def constantRows (hm : 1<m) (ho : Odd m) (h3 : 3∣m)
    (hp : p.Prime) (hp11 : 11≤p) (hc : m.Coprime p)
    (A : CoreMarginLaw m J δ p) (hr : ∀ a i,p • Additive.ofMul (A.phase a i)=0) :
    RowLaw (m*p) J (fun h=>if (crt hc h).1=0 then (p:ℝ)*m else -((p:ℝ)*δ)) powers := by
  let L := ofCore A powers (powers_safe hp hp11)
  let Z (a : J) (x : ZMod (m*p)) := L.phase a (crt hc x).1
  refine ⟨L.weight,Z,L.nonneg,L.mass,?_,?_,?_,?_,?_⟩
  · intro a
    exact column_array_legal hm hp (ho.mul (hp.odd_of_ne_two (by omega))) hc
      (fun i _=>Additive.ofMul (A.phase a i)) (fun i _=>by rw [A.reflect])
      (fun _=>legal_harmonic hm _ (A.legal a)) (fun i=>by simp [ZMod.card,hr])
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
  · intro k hk
    have e : m*p/3=m/3*p := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0<3)
      rw [Nat.div_mul_cancel (dvd_mul_of_dvd_left h3 p),mul_right_comm,Nat.div_mul_cancel h3]
    obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime p m).mpr hc.symm
    have hz (a : J) : Z a ((m*p/3:ℕ):ZMod (m*p))=L.phase a ((m/3:ℕ):ZMod m) := by
      unfold Z
      rw [e,map_natCast,Nat.cast_mul]
      change L.phase a (((m/3:ℕ):ZMod m)*(p:ZMod m))=_
      rw [mul_comm,← hu]
      rcases unit_third h3 u with h|h
      · rw [h]
      · rw [h,L.reflect]
    simp_rw [hz]
    exact L.distinguished k hk

theorem initial_grid (hm : 15≤m) (ho : Odd m) (h3 : 3∣m)
    (hp : p.Prime) (he : p=11 ∨ p=13) (hc : m.Coprime p)
    (A : CoreMarginLaw m J δ p) (hr : ∀ a i,p • Additive.ofMul (A.phase a i)=0)
    (hδ : 2/5≤δ ∨ (105≤m ∧ 17/50≤δ)) :
    Budget (m*p) 3 powers := by
  let : Fact p.Prime := ⟨hp⟩
  have hm' : (15:ℝ)≤m := by exact_mod_cast hm
  have hp' : (11:ℝ)≤p := by exact_mod_cast (show 11≤p by omega)
  have hδ' : 0<δ := by rcases hδ with h|h <;> linarith
  have ha : 0<(p:ℝ)*((m:ℝ)-1)/((p:ℝ)-1) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨n,⟨B⟩⟩ := CyclePilotBalancedNegative.balanced_negative
    (by omega : 1<m) ho (by omega : 11≤p) hc powers (powers_safe hp (by omega))
  obtain ⟨D⟩ := balance (fun h=>(crt hc h).1=0) ((p:ℝ)*δ) ((p:ℝ)*m) _
    (by positivity) ha (by positivity)
    (constantRows (by omega) ho h3 hp (by omega) hc A hr) B
  apply HasMargin.retarget (HasMargin.ofLaw D) (ho.mul (hp.odd_of_ne_two (by omega)))
    powers_ne _ (by norm_num)
  have hpp : 0<(p:ℝ)-1 := by linarith
  have hh : 0<(p:ℝ)*((m:ℝ)-1)/((p:ℝ)-1)+p*m+p*δ := by positivity
  apply (le_div_iff₀ hh).mpr
  rcases he with rfl|rfl <;> norm_num <;> rcases hδ with h|⟨h,h'⟩
  all_goals try have hm105 : (105:ℝ)≤m := by exact_mod_cast h
  all_goals nlinarith

#print axioms root_order
#print axioms initial_grid
end CyclePilotCoreEnvelope
