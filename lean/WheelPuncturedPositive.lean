import WheelPuncturedRows
import CyclePilotExceptionPositiveLaw

noncomputable section
namespace WheelPuncturedPositive
open scoped BigOperators ComplexConjugate
open Finset CyclePilotPrimeIntroCRT CyclePilotExceptionLayout CyclePilotExceptionGrid
open CyclePilotExceptionTwirl CyclePilotExceptionPhysicalPairs CyclePilotExceptionAverage
open CyclePilotExceptionOverlap CyclePilotCoreFiniteRetarget WheelPuncturedRows
open CyclePilotExceptionRowFormula CyclePilotExceptionFilteredMoments
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (2*m)] [NeZero (m*p)]
variable {R K J : Type} [Fintype R] [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]
variable [Fact p.Prime]

theorem point_diff_zero {A:Type} [Fintype A] (hc:m.Coprime p)
    (reg:Finset (ZMod p)) (hreg:(0:ZMod p)∉reg)
    (Z:A→ZMod (m*p)→Circle) (Q:A→ℝ) (B:ZMod m→ZMod m→ℂ)
    (hD:∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*conj (Z a y:ℂ))=
      differenceTarget reg B (crt hc x) (crt hc y)) (h:ZMod (m*p)) (hh:h≠0) :
    ∑ a:A×Nonzero (p:=p),(twirlWeight Q a:ℂ)*((twirlPhase hc Z a h:ℂ)*conj (twirlPhase hc Z a 0:ℂ))=0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [twirlWeight,twirlPhase,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,mul_zero,←sum_div,←mul_assoc]
  rw [div_eq_zero_iff]; left; apply sum_eq_zero
  intro u _
  rw [hD]
  have hn : (liftUnit hc u:ZMod (m*p))*h≠0 := fun he=>hh ((liftUnit hc u).isUnit.mul_left_cancel (by simpa using he))
  have hn' : crt hc ((liftUnit hc u:ZMod (m*p))*h)≠0 := fun he=>hn ((crt hc).injective (by simpa using he))
  simp [differenceTarget,hreg,hn',← map_mul]

theorem point_sum_zero {A:Type} [Fintype A] (hc:m.Coprime p)
    (reg:Finset (ZMod p)) (hreg:(0:ZMod p)∉reg)
    (Z:A→ZMod (m*p)→Circle) (Q:A→ℝ) (B:ZMod m→ZMod m→ℂ)
    (hS:∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*(Z a y:ℂ))=
      sumTarget reg B (crt hc x) (crt hc y)) (h:ZMod (m*p)) :
    ∑ a:A×Nonzero (p:=p),(twirlWeight Q a:ℂ)*((twirlPhase hc Z a h:ℂ)*(twirlPhase hc Z a 0:ℂ))=0 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [twirlWeight,twirlPhase,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,mul_zero,←sum_div,←mul_assoc]
  rw [div_eq_zero_iff]; left; apply sum_eq_zero
  intro u _
  rw [hS]
  simp [sumTarget,hreg]

/-- The exceptional layout's distinguished zero coordinate is
uncorrelated with the other phase coordinates. Thus removing its row
term leaves precisely the previously certified ordinary moments. -/
theorem positive_punctured {δ:ℝ} {P0:Finset ℤ} (B:FiniteMarginLaw m J δ P0)
    (hm:1<m) (hom:Odd m) (hop:Odd p) (hc:m.Coprime p) (L:Layout p R K)
    (hpow:(3∣m ∧ (∃ k:K,∀ l:K,l=k)) →
      ∑ a,(B.weight a:ℂ)*((B.phase a ((m/3:ℕ):ZMod m))^(Fintype.card R:ℤ):Circle)=0) :
    ∃ n:ℕ, Nonempty (RowLaw (m*p) ((J×(K→Fin n×Fin 2))×Nonzero (p:=p))
      (rowValue (Fintype.card R) δ hc)) := by
  classical
  have hp:p.Prime := Fact.out
  have hN:1<m*p := by have := Nat.le_mul_of_pos_right m hp.pos; omega
  obtain ⟨n,Z,Q,hq,hqm,hz,hr,hD,hS,_⟩ := legal_filtered_pairs hm hom hp (hom.mul hop) hc L
    B.phase B.weight B.nonneg B.mass B.legal B.reflect hpow ∅ (by simp) 0 (by simp)
  refine ⟨n,⟨⟨twirlWeight Q,twirlPhase hc Z,?_,twirl_mass Q hqm,?_,?_,?_,?_⟩⟩⟩
  · intro a
    exact div_nonneg (hq a.1) (by positivity)
  · intro a
    exact unit_legal hN (hom.mul hop) (Z a.1) (hz a.1) (hr a.1) (liftUnit hc a.2)
  · intro a x
    simp [twirlPhase,mul_neg,hr]
  · intro h hh
    unfold WheelPuncturedLaw.D
    simp_rw [mul_sub,sum_sub_distrib]
    rw [←reg_card L,twirl_actual_diff B hom hop hc (regSet L) (reg_reflect L) (center_not_reg L) Z Q hD h hh,
      point_diff_zero hc (regSet L) (center_not_reg L) Z Q _ hD h hh,sub_zero]
  · intro h
    unfold WheelPuncturedLaw.S
    simp_rw [mul_sub,sum_sub_distrib]
    rw [twirl_actual_sum B hc (regSet L) Z Q hS h,point_sum_zero hc (regSet L) (center_not_reg L) Z Q _ hS h,sub_zero]

#print axioms positive_punctured
end WheelPuncturedPositive
