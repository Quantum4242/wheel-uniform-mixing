import WheelEvenCharacterTransfer

noncomputable section
namespace WheelSignedMean
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelOddFamilies WheelLabelLaw WheelOddReference CyclePilotCharacterWindow CyclePilotCorrelation WheelSectorCharacters
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
variable {F C:Type} [Fintype F] [DecidableEq F] [AddCommGroup F] [Fintype C] [DecidableEq C] [AddCommGroup C]

/-- Nontrivial characters of a separating finite group, independently
averaged against every charge character. Unlike two independent sector
labels, opposite spectral sheets may have opposite first labels. -/
theorem signed_mean (hF:1<Fintype.card F) (x:F×C) :
    (∑ a:AddChar F ℂ×AddChar C ℂ,
      ((catWeight false a.1/(Fintype.card C:ℝ)):ℂ)*prodChar a.1 a.2 x)=
      if x.2=0 then (if x.1=0 then 1 else -1/((Fintype.card F:ℂ)-1)) else 0 := by
  classical
  have hC:(Fintype.card C:ℂ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=C)).ne'
  rw [Fintype.sum_prod_type]
  have he (a:AddChar F ℂ) : ∑ b:AddChar C ℂ,((catWeight false a/(Fintype.card C:ℝ)):ℂ)*prodChar a b x =
      ((catWeight false a:ℂ)*a x.1)*(if x.2=0 then 1 else 0) := by
    simp only [prodChar_apply,Complex.ofReal_div,Complex.ofReal_natCast]
    simp_rw [show ∀ b:AddChar C ℂ, (catWeight false a:ℂ)/(Fintype.card C:ℂ)*(a x.1*b x.2)=
        ((catWeight false a:ℂ)*a x.1/(Fintype.card C:ℂ))*b x.2 by intro b; ring]
    rw [← mul_sum,AddChar.sum_apply_eq_ite]
    by_cases h:x.2=0 <;> simp [h,AddChar.card_eq] <;> field_simp
  simp_rw [he,← sum_mul,cat_mean hF]
  by_cases h:x.2=0 <;> by_cases h':x.1=0 <;> simp [h,h',CyclePilotCorrelatedCategories.factor,Complex.ofReal_div,Complex.ofReal_sub]


#print axioms signed_mean
end WheelSignedMean
