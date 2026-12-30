import CyclePilotPrimePowerCharacterUAM

/-! A random translation in a product of finite cyclic groups gives
the exact two-coordinate collision probability 1/N. Proved by one
translation double count, rather than permutation/marginal machinery. -/
noncomputable section
namespace CyclePilotExcessPool
open scoped BigOperators
open Finset
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [AddCommGroup T] [DecidableEq T]

theorem translate_match_sum (r s : I) (hrs : r≠s) (a b : T) (c : ℂ) :
    (Fintype.card T:ℂ)*(∑ u : I→T,if a+u r=b+u s then c else 0)=
      (Fintype.card (I→T):ℂ)*c := by
  classical
  let F (u : I→T) : ℂ := if a+u r=b+u s then c else 0
  let shift (t : T) : I→T := Function.update 0 r t
  have hshift (t : T) :
      ∑ u : I→T,F (u+shift t)=∑ u : I→T,F u :=
    Equiv.sum_comp (Equiv.addRight (shift t)) F
  have hpoint (u : I→T) (t : T) :
      F (u+shift t)=if t=b+u s-a-u r then c else 0 := by
    unfold F
    simp only [Pi.add_apply,shift,Function.update_self,Function.update_of_ne hrs.symm,Pi.zero_apply,add_zero]
    have he : a+(u r+t)=b+u s ↔ t=b+u s-a-u r := by
      constructor
      · intro h; calc
          t = (a+(u r+t))-a-u r := by abel
          _ = b+u s-a-u r := by rw [h]
      · intro h; rw [h]; abel
    by_cases hh : a+(u r+t)=b+u s
    · simp [hh,he.mp hh]
    · have hne : t≠b+u s-a-u r := fun h=>hh (he.mpr h)
      simp [hh,hne]
  calc
    _ = ∑ t : T,∑ u : I→T,F (u+shift t) := by
      simp_rw [hshift]
      simp [F,nsmul_eq_mul]
    _ = ∑ u : I→T,∑ t : T,F (u+shift t) := sum_comm
    _ = ∑ u : I→T,c := by simp_rw [hpoint]; simp
    _ = _ := by simp [nsmul_eq_mul]

theorem translate_match_average [Nonempty T] (r s : I) (hrs : r≠s) (a b : T) (c : ℂ) :
    (∑ u : I→T,if a+u r=b+u s then c else 0)/(Fintype.card (I→T):ℂ)
      =c/(Fintype.card T:ℂ) := by
  have hT : (Fintype.card T:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hI : (Fintype.card (I→T):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_div_iff hI hT).mpr
  rw [mul_comm _ (Fintype.card T:ℂ),translate_match_sum r s hrs a b c,mul_comm]

#print axioms translate_match_sum
#print axioms translate_match_average
end CyclePilotExcessPool
