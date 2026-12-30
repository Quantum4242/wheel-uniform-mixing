import WheelFourier
import Mathlib.Data.ZMod.Units

noncomputable section
namespace WheelOddMoments
open Finset
variable {n : ℕ} [NeZero n]

/-- At every nonzero lag of an odd cycle, exactly one pair of
nonzero indices is a reflected equal-label pair. There are exactly
two terms meeting the deleted zero index. All remaining terms
are different-label pairs. -/
theorem odd_punctured_moment_general (hodd : Odd n) (c : ℂ)
    (M : ZMod n → ZMod n → ℂ)
    (hzero₁ : ∀ j, j≠0 → M 0 j=0)
    (hzero₂ : ∀ j, j≠0 → M j 0=0)
    (href : ∀ j, j≠0 → M (-j) j=1)
    (hother : ∀ i j, i≠0 → j≠0 → i≠j → i≠-j → M i j=c)
    (d : ZMod n) (hd : d≠0) :
    ∑ j, M (j+d) j = 1+((n:ℂ)-3)*c := by
  classical
  have hu : IsUnit (2:ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hodd.coprime_two_left
  obtain ⟨u,hu'⟩ := hu
  let s : ZMod n := -(↑(u⁻¹) * d)
  have hs : (2:ZMod n)*s = -d := by
    rw [← hu']
    simp [s,← mul_assoc]
  have hsol (j : ZMod n) : j+d = -j ↔ j=s := by
    constructor
    · intro h
      apply u.isUnit.mul_left_cancel
      rw [hu',hs]
      calc
        _ = j+j := by ring
        _ = -d := by linear_combination h
    · intro h
      rw [h]
      linear_combination hs
  have hs0 : s≠0 := by
    intro h
    rw [h,mul_zero] at hs
    exact hd (neg_eq_zero.mp hs.symm)
  have hsd : s≠-d := by
    intro h
    have hz := (hsol s).mpr rfl
    rw [h,neg_add_cancel,neg_neg] at hz
    exact hd hz.symm
  have hf (j : ZMod n) : M (j+d) j =
      c + (if j=0 then -c else 0) + (if j=-d then -c else 0) +
          (if j=s then 1-c else 0) := by
    by_cases hj:j=0
    · subst j
      simp [hzero₂ d hd,hd,Ne.symm hs0]
    by_cases hk:j=-d
    · subst j
      simp [hzero₁ (-d) (neg_ne_zero.mpr hd),hd,Ne.symm hsd]
    by_cases hl:j=s
    · subst j
      rw [(hsol s).mpr rfl,href s hs0]
      simp [hs0,hsd]
    · have h1:j+d≠0 := by
        intro hz
        apply hk
        exact eq_neg_of_add_eq_zero_left hz
      have h2:j+d≠j := by
        intro hz
        exact hd (add_left_cancel (hz.trans (add_zero j).symm))
      rw [hother _ _ h1 hj h2 (fun hz=>hl ((hsol j).mp hz))]
      simp [hj,hk,hl]
  simp_rw [hf,sum_add_distrib]
  simp [ZMod.card]
  ring

theorem odd_punctured_moment (hodd : Odd n) (hn : 3<n)
    (M : ZMod n → ZMod n → ℂ)
    (hzero₁ : ∀ j, j≠0 → M 0 j=0) (hzero₂ : ∀ j, j≠0 → M j 0=0)
    (href : ∀ j, j≠0 → M (-j) j=1)
    (hother : ∀ i j, i≠0 → j≠0 → i≠j → i≠-j → M i j= -(1/((n:ℂ)-3)))
    (d : ZMod n) (hd : d≠0) : ∑ j,M (j+d) j=0 := by
  rw [odd_punctured_moment_general hodd _ M hzero₁ hzero₂ href hother d hd]
  have hnc : (n:ℂ)-3≠0 := by
    have hR : (n:ℝ)-3≠0 := by
      have hh : (3:ℝ)<n := by exact_mod_cast hn
      linarith
    exact_mod_cast hR
  field_simp
  ring

#print axioms odd_punctured_moment_general
#print axioms odd_punctured_moment
end WheelOddMoments

