import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of selecting two adjacent odd exception sizes. The weighted
mean is fixed by the equality of cross-displacement rows, not by
a numerical approximation. -/
noncomputable section
namespace CyclePilotCoreExceptionMixture

def fraction (p ρ e E : ℝ) : ℝ :=
  (p-E)*(E-ρ)/((p-e)*(ρ-e)+(p-E)*(E-ρ))

theorem denominator_pos (p ρ e E : ℝ)
    (he : e≤ρ) (hE : ρ≤E) (hgap : e<E) (hp : E<p) :
    0<(p-e)*(ρ-e)+(p-E)*(E-ρ) := by
  by_cases h:ρ=e
  · subst ρ
    simp only [sub_self,mul_zero,zero_add]
    exact mul_pos (by linarith) (by linarith)
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.mpr (lt_of_le_of_ne he (Ne.symm h))))
      (mul_nonneg (by linarith) (by linarith))

theorem fraction_bounds (p ρ e E : ℝ)
    (he : e≤ρ) (hE : ρ≤E) (hgap : e<E) (hp : E<p) :
    0≤fraction p ρ e E ∧ fraction p ρ e E≤1 := by
  have hd := denominator_pos p ρ e E he hE hgap hp
  unfold fraction
  exact ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le,
    (div_le_one hd).2 (by linarith [mul_nonneg (show 0≤p-e by linarith) (sub_nonneg.mpr he)])⟩

theorem weighted_balance (p ρ e E : ℝ)
    (he : e≤ρ) (hE : ρ≤E) (hgap : e<E) (hp : E<p) :
    let θ := fraction p ρ e E
    θ*(p-e)*(e-ρ)+(1-θ)*(p-E)*(E-ρ)=0 := by
  dsimp [fraction]
  field_simp [ne_of_gt (denominator_pos p ρ e E he hE hgap hp)]
  ring

theorem regular_mean (p ρ e E : ℝ) (θ : ℝ)
    (hb : θ*(p-e)*(e-ρ)+(1-θ)*(p-E)*(E-ρ)=0) :
    let μ := θ*e+(1-θ)*E
    θ*(p-e)+(1-θ)*(p-E)=p-μ ∧
    θ*(p-e)*(p-e-1)+(1-θ)*(p-E)*(p-E-1)=(p-μ)*(p-ρ-1) := by
  dsimp
  constructor
  · ring
  · linear_combination -hb

theorem cross_balance (p m ρ r : ℝ) (θ : ℝ) (rA rB : ℝ)
    (hp : 1<p) (hρ : 0<ρ)
    (hr : θ*rA+(1-θ)*rB=r)
    (ha : θ*rA*(rA-1)+(1-θ)*rB*(rB-1)=r*(p-ρ-1)) :
    (θ*(1-rA/ρ)+(1-θ)*(1-rB/ρ)=1-r/ρ) ∧
    (θ*(rA*(rA-1)/(p-1)*(-1/ρ)+1-rA/(p-1))+
      (1-θ)*(rB*(rB-1)/(p-1)*(-1/ρ)+1-rB/(p-1))=1-r/ρ) ∧
    (θ*(rA*(rA-1)/(p-1)*m+1-rA/(p-1))+
      (1-θ)*(rB*(rB-1)/(p-1)*m+1-rB/(p-1))=
      (1-r/ρ)+r*(p-ρ-1)/(p-1)*(m+1/ρ)) := by
  have hp0 : p-1≠0 := by linarith
  have hρ0 : ρ≠0 := hρ.ne'
  constructor
  · field_simp; linear_combination -hr
  constructor
  · field_simp; linear_combination -ha-ρ*hr
  · field_simp; linear_combination m*ρ*ha-ρ*hr

#print axioms fraction_bounds
#print axioms weighted_balance
#print axioms regular_mean
#print axioms cross_balance
end CyclePilotCoreExceptionMixture
