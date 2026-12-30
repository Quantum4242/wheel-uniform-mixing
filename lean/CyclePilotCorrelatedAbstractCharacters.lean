import CyclePilotCorrelatedCategories
import CyclePilotCharacterWindow

/-! Correlated character laws for arbitrary additive label groups, given
finite nontrivial-character orthogonality tables. -/
noncomputable section
namespace CyclePilotCorrelatedAbstractCharacters
open scoped BigOperators
open Finset AddChar CyclePilotCharacterWindow CyclePilotCorrelatedCategories

variable {G H I J : Type*} [AddCommGroup G] [AddCommGroup H]
  [Fintype I] [Fintype J]

abbrev Index (I J : Type*) := Bool × Bool × I × J

def sectorChar (χ : I → AddChar G Circle) (s : Bool) (u : I) : AddChar G Circle :=
    if s then 1 else χ u

def jointChar (χ : I → AddChar G Circle) (ψ : J → AddChar H Circle)
    (j : Index I J) : AddChar (G × H) Circle where
  toFun x := sectorChar χ j.1 j.2.2.1 x.1 * sectorChar ψ j.2.1 j.2.2.2 x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add_eq_mul]
    ac_rfl

def weight (P : Bool → Bool → ℝ) (j : Index I J) : ℝ :=
    P j.1 j.2.1 / ((Fintype.card I : ℝ)*(Fintype.card J : ℝ))

theorem joint_ch (χ : I → AddChar G Circle) (ψ : J → AddChar H Circle)
    (j : Index I J) (x : G × H) :
    ch (jointChar χ ψ j) x =
      ch (sectorChar χ j.1 j.2.2.1) x.1 * ch (sectorChar ψ j.2.1 j.2.2.2) x.2 :=
  Circle.coe_mul _ _

theorem sector_sum [DecidableEq G] (hI : 0<Fintype.card I)
    (χ : I → AddChar G Circle) (hχ : ∀ x : G,x≠0 → ∑ u : I,ch (χ u) x = -1)
    (s : Bool) (x : G) :
    ∑ u : I, ch (sectorChar χ s u) x =
      (Fintype.card I : ℂ) * ↑(factor ((Fintype.card I:ℝ)+1) s (decide (x=0))) := by
  classical
  have hiC : (Fintype.card I : ℂ)≠0 := by exact_mod_cast (ne_of_gt hI)
  cases s
  · by_cases hx : x=0
    · simp [hx,sectorChar,ch,factor]
    · simp only [sectorChar,Bool.false_eq_true,if_false,hχ x hx,hx,decide_false,factor]
      push_cast
      field_simp [hiC]
      <;> ring
  · by_cases hx : x=0 <;> simp [sectorChar,ch,factor,hx]

theorem weight_nonneg (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (P : Bool → Bool → ℝ) (hP : ∀ s t, 0≤P s t) (j : Index I J) :
    0≤weight P j :=
  div_nonneg (hP _ _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem weight_sum (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (P : Bool → Bool → ℝ) (hP : ∑ s : Bool,∑ t : Bool,P s t=1) :
    ∑ j : Index I J,weight P j = 1 := by
  classical
  have hiR : (Fintype.card I:ℝ)≠0 := by exact_mod_cast (ne_of_gt hI)
  have hjR : (Fintype.card J:ℝ)≠0 := by exact_mod_cast (ne_of_gt hJ)
  simp only [Index,Fintype.sum_prod_type,weight,sum_const, nsmul_eq_mul]
  have hh (s t : Bool) : (Fintype.card I:ℝ)*((Fintype.card J:ℝ)*(P s t/((Fintype.card I:ℝ)*(Fintype.card J:ℝ)))) = P s t := by
    field_simp [hiR,hjR]
    <;> ring
  simp only [Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
  simp_rw [mul_assoc,hh]
  exact hP

theorem joint_mean [DecidableEq G] [DecidableEq H]
    (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (χ : I → AddChar G Circle) (ψ : J → AddChar H Circle)
    (hχ : ∀ x : G,x≠0 → ∑ u : I,ch (χ u) x = -1)
    (hψ : ∀ x : H,x≠0 → ∑ u : J,ch (ψ u) x = -1)
    (P : Bool → Bool → ℝ) (x : G × H) :
    ∑ j : Index I J, weight P j * (ch (jointChar χ ψ j) x).re =
      ∑ s : Bool, ∑ t : Bool, P s t * factor ((Fintype.card I:ℝ)+1) s (decide (x.1=0)) *
        factor ((Fintype.card J:ℝ)+1) t (decide (x.2=0)) := by
  classical
  have hiC : (Fintype.card I:ℂ)≠0 := by exact_mod_cast (ne_of_gt hI)
  have hjC : (Fintype.card J:ℂ)≠0 := by exact_mod_cast (ne_of_gt hJ)
  have hc : ∑ j : Index I J, (weight P j : ℂ)*(ch (jointChar χ ψ j) x) =
      ∑ s : Bool,∑ t : Bool, ↑(P s t * factor ((Fintype.card I:ℝ)+1) s (decide (x.1=0)) * factor ((Fintype.card J:ℝ)+1) t (decide (x.2=0))) := by
    simp only [Index,Fintype.sum_prod_type,weight,joint_ch]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro t ht
    push_cast
    have hterm (u : I) :
        (∑ v : J, ((P s t:ℝ):ℂ)/((Fintype.card I:ℂ)*(Fintype.card J:ℂ))*
          (ch (sectorChar χ s u) x.1 * ch (sectorChar ψ t v) x.2)) =
        (((P s t:ℝ):ℂ)/((Fintype.card I:ℂ)*(Fintype.card J:ℂ))*ch (sectorChar χ s u) x.1)*
          ∑ v : J,ch (sectorChar ψ t v) x.2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      ring
    simp_rw [hterm,sector_sum hJ ψ hψ]
    rw [← sum_mul, ← mul_sum,sector_sum hI χ hχ]
    field_simp [hiC,hjC]
    <;> ring
  have hr := congrArg Complex.re hc
  simpa [Complex.re_sum,Complex.mul_re] using hr

theorem correlated_character_law [DecidableEq G] [DecidableEq H]
    (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (χ : I → AddChar G Circle) (ψ : J → AddChar H Circle)
    (hχ : ∀ x : G,x≠0 → ∑ u : I,ch (χ u) x = -1)
    (hψ : ∀ x : H,x≠0 → ∑ u : J,ch (ψ u) x = -1)
    (c d : ℝ) (hpos : ∀ s t, 0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1) c d s t) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∃ q : Index I J → ℝ,
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      ∀ x : G × H, (1-ε)*∑ j,q j*(ch (jointChar χ ψ j) x).re =
        if x.1=0 then (if x.2=0 then 1-ε else c) else (if x.2=0 then c else d) := by
  classical
  have hiR : (0:ℝ)<Fintype.card I := by exact_mod_cast hI
  have hjR : (0:ℝ)<Fintype.card J := by exact_mod_cast hJ
  obtain ⟨ε,hε,hε1,P,hP,hP1,hmom⟩ := strict_slack _ _ c d (by linarith) (by linarith) hpos
  refine ⟨ε,hε,hε1.le,weight P,weight_nonneg hI hJ P hP,weight_sum hI hJ P hP1,?_⟩
  intro x
  rw [joint_mean hI hJ χ ψ hχ hψ]
  simpa using hmom (decide (x.1=0)) (decide (x.2=0))

#print axioms sector_sum
#print axioms weight_sum
#print axioms joint_mean
#print axioms correlated_character_law
end CyclePilotCorrelatedAbstractCharacters
