import WheelEvenSectorMoments
import WheelClock

noncomputable section
namespace WheelSectorCharacters
open scoped BigOperators
open Finset AddChar WheelLabelLaw WheelPhaseLaw WheelOddReference CyclePilotCorrelatedCategories
variable {A B:Type} [Fintype A] [DecidableEq A] [AddCommGroup A]
  [Fintype B] [DecidableEq B] [AddCommGroup B]

/-- Uniform character distribution conditional on identity/nonidentity. -/
def catWeight (b:Bool) (ψ:AddChar A ℂ) : ℝ := by
  classical
  exact if ψ=0 then (if b then 1 else 0) else (if b then 0 else 1/((Fintype.card A:ℝ)-1))

theorem cat_nonneg (hA:1<Fintype.card A) (b:Bool) (ψ:AddChar A ℂ) : 0≤catWeight b ψ := by
  classical
  have hp : 0<(Fintype.card A:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hA)
  unfold catWeight
  split_ifs <;> positivity

theorem cat_mean (hA:1<Fintype.card A) (b:Bool) (a:A) :
    ∑ ψ:AddChar A ℂ,(catWeight b ψ:ℂ)*ψ a = (factor (Fintype.card A) b (decide (a=0)):ℂ) := by
  classical
  have hc : (Fintype.card A:ℂ)-1≠0 := by
    have hr : (Fintype.card A:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hA))
    exact_mod_cast hr
  cases b
  · have he (ψ:AddChar A ℂ) : (catWeight false ψ:ℂ)*ψ a=
        (1/((Fintype.card A:ℂ)-1))*(ψ a-(if ψ=0 then 1 else 0)) := by
      by_cases h:ψ=0 <;> simp [catWeight,h,Complex.ofReal_div,Complex.ofReal_sub]
    simp_rw [he,← mul_sum,sum_sub_distrib]
    rw [AddChar.sum_apply_eq_ite]
    simp only [sum_ite_eq',mem_univ,if_true,AddChar.card_eq]
    by_cases ha:a=0 <;> simp [factor,ha,Complex.ofReal_div,Complex.ofReal_sub,hc] <;> field_simp
  · have he (ψ:AddChar A ℂ) : (catWeight true ψ:ℂ)*ψ a=(if ψ=0 then 1 else 0) := by
      by_cases h:ψ=0 <;> simp [catWeight,h]
    simp_rw [he]
    by_cases ha:a=0 <;> simp [factor,ha]

theorem cat_mass (hA:1<Fintype.card A) (b:Bool) : ∑ ψ:AddChar A ℂ,catWeight b ψ=1 := by
  have hh := cat_mean hA b (0:A)
  simp [factor,← Complex.ofReal_sum] at hh
  exact_mod_cast hh

/-- Product character, evaluated on the two independent sector labels. -/
def prodChar (ψ:AddChar A ℂ) (χ:AddChar B ℂ) : AddChar (A×B) ℂ where
  toFun x:=ψ x.1*χ x.2
  map_zero_eq_one':=by simp
  map_add_eq_mul' x y:=by simp [map_add_eq_mul]; ring

theorem prodChar_apply (ψ:AddChar A ℂ) (χ:AddChar B ℂ) (x:A×B) : prodChar ψ χ x=ψ x.1*χ x.2 := rfl

abbrev J (A B:Type) [AddCommGroup A] [AddCommGroup B] := (Bool×Bool)×(AddChar A ℂ×AddChar B ℂ)
def w (P:Bool→Bool→ℝ) (j:J A B) : ℝ := P j.1.1 j.1.2*catWeight j.1.1 j.2.1*catWeight j.1.2 j.2.2

theorem w_nonneg (hA:1<Fintype.card A) (hB:1<Fintype.card B) (P:Bool→Bool→ℝ) (hP:∀ a b,0≤P a b) (j:J A B) :
    0≤w P j := mul_nonneg (mul_nonneg (hP _ _) (cat_nonneg hA _ _)) (cat_nonneg hB _ _)

theorem joint_mean (hA:1<Fintype.card A) (hB:1<Fintype.card B) (P:Bool→Bool→ℝ) (x:A×B) :
    ∑ j:J A B,(w P j:ℂ)*prodChar j.2.1 j.2.2 x=
    ∑ a:Bool,∑ b:Bool,(P a b:ℂ)*(factor (Fintype.card A) a (decide (x.1=0)):ℂ)*(factor (Fintype.card B) b (decide (x.2=0)):ℂ) := by
  classical
  simp only [J,Fintype.sum_prod_type,w,prodChar_apply,Complex.ofReal_mul]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have hh (ψ:AddChar A ℂ) (χ:AddChar B ℂ) : (P a b:ℂ)*(catWeight a ψ:ℂ)*(catWeight b χ:ℂ)*(ψ x.1*χ x.2)=
    (P a b:ℂ)*((catWeight a ψ:ℂ)*ψ x.1)*((catWeight b χ:ℂ)*χ x.2) := by ring
  simp_rw [hh,← mul_sum]
  rw [cat_mean hB]
  rw [← sum_mul,← mul_sum,cat_mean hA]

theorem w_mass (hA:1<Fintype.card A) (hB:1<Fintype.card B) (P:Bool→Bool→ℝ) (hP:∑ a:Bool,∑ b:Bool,P a b=1) : ∑ j:J A B,w P j=1 := by
  have hh := joint_mean hA hB P (0:A×B)
  simp [factor,prodChar_apply,← Complex.ofReal_sum] at hh
  have hhP : (∑ a:Bool,∑ b:Bool,(P a b:ℂ))=1 := by exact_mod_cast hP
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact hh.trans (by simpa [Fintype.sum_bool] using hhP)

#print axioms cat_mean
#print axioms joint_mean
#print axioms w_mass
end WheelSectorCharacters
