import CyclePilotRadicalArithmetic
import Mathlib.Tactic.IntervalCases

/-! Canonical factor arithmetic for the small-excess odd double starts.
No phase law or graph-specific certificate enters this classification. -/
namespace CyclePilotSmallExcessDouble
open scoped BigOperators
open Finset CyclePilotRadical
theorem radical_idem (m : ℕ) : radical (radical m)=radical m := by
  simp [radical,Nat.primeFactors_prod_primeFactors]

theorem radical_excess_one (m : ℕ) : excess (radical m)=1 := by
  unfold excess
  rw [radical_idem]
  exact Nat.div_self (NeZero.pos (radical m))

/-- Small excess means precisely one of the odd integers less than seven. -/
def SmallExcess (m : ℕ) : Prop := excess m=1 ∨ excess m=3 ∨ excess m=5

theorem small_base {m : ℕ} [NeZero m] (ho : Odd m)
    (hcore : ¬(15∣m ∨ 21∣m)) (hex : SmallExcess m) :
    let a := excess m * ∏ p∈m.primeFactors with p<11,p
    a=1 ∨ a=3 ∨ a=5 ∨ a=7 ∨ a=9 ∨ a=25 ∨ a=35 ∨ a=175 := by
  have h2 : ¬2∣m := fun h=>Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h)
  have he : m.primeFactors.filter (· < 11)=
    (((if 3∣m then {3} else ∅) ∪ (if 5∣m then {5} else ∅)) ∪
      (if 7∣m then {7} else ∅) : Finset ℕ) := by
    ext p
    have hsmall : p.Prime ∧ p<11 ↔ p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      by_cases h : p<11
      · interval_cases p <;> decide
      · omega
    simp only [mem_filter,Nat.mem_primeFactors_of_ne_zero (NeZero.ne m),mem_union]
    rw [and_right_comm,hsmall]
    split_ifs <;> simp only [mem_singleton,notMem_empty] <;> grind
  have h15 : 3∣m → 5∣m → False :=
    fun h3 h5 => hcore (Or.inl ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5))
  have h21 : 3∣m → 7∣m → False :=
    fun h3 h7 => hcore (Or.inr ((by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7))
  have hdx : excess m∣m := ⟨radical m,(excess_mul_radical m).symm⟩
  have h3x : excess m=3 → 3∣m := fun h => h ▸ hdx
  have h5x : excess m=5 → 5∣m := fun h => h ▸ hdx
  dsimp only
  rw [he]
  by_cases h3 : 3∣m <;> by_cases h5 : 5∣m <;> by_cases h7 : 7∣m
  all_goals try exact False.elim (h15 h3 h5)
  all_goals try exact False.elim (h21 h3 h7)
  all_goals simp only [h3,h5,h7,ite_true,ite_false]
  all_goals rcases hex with hx|hx|hx
  all_goals rw [hx]
  all_goals first | decide | exact False.elim (h3 (h3x hx)) | exact False.elim (h5 (h5x hx))

#print axioms radical_idem
#print axioms radical_excess_one
#print axioms small_base
end CyclePilotSmallExcessDouble
