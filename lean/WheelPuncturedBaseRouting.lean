import WheelPuncturedHighPrimeRoute
import CyclePilotSmallStartArithmetic
import Mathlib.Data.Nat.GCD.BigOperators

namespace WheelPuncturedBaseRouting
open scoped BigOperators
open Finset CyclePilotRadical CyclePilotSmallExcessDouble WheelPuncturedLargePrime WheelPuncturedReduction
open CyclePilotCoreFiniteRetarget
theorem small_base_all {m : ℕ} [NeZero m] (ho : Odd m)
    (hex : SmallExcess m) :
    let a := excess m * ∏ p∈m.primeFactors with p<11,p
    a=1 ∨ a=3 ∨ a=5 ∨ a=7 ∨ a=9 ∨ a=25 ∨ a=15 ∨ a=21 ∨ a=35 ∨ a=45 ∨ a=63 ∨ a=75 ∨ a=105 ∨ a=175 ∨ a=315 ∨ a=525 := by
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
  have hdx : excess m∣m := ⟨radical m,(excess_mul_radical m).symm⟩
  have h3x : excess m=3 → 3∣m := fun h => h ▸ hdx
  have h5x : excess m=5 → 5∣m := fun h => h ▸ hdx
  dsimp only
  rw [he]
  by_cases h3 : 3∣m <;> by_cases h5 : 5∣m <;> by_cases h7 : 7∣m
  all_goals simp only [h3,h5,h7,ite_true,ite_false]
  all_goals rcases hex with hx|hx|hx
  all_goals rw [hx]
  all_goals first | decide | exact False.elim (h3 (h3x hx)) | exact False.elim (h5 (h5x hx))


def Base (b:ℕ) : Prop := b=1 ∨ b=3 ∨ b=5 ∨ b=7 ∨ b=9 ∨ b=25 ∨ b=15 ∨ b=21 ∨ b=35 ∨ b=45 ∨ b=63 ∨ b=75 ∨ b=105 ∨ b=175 ∨ b=315 ∨ b=525

theorem base_dvd (b:ℕ) (hb:Base b) : b∣105^2 := by
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem base_pos (b:ℕ) (hb:Base b) : 0<b := by
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem base_odd (b:ℕ) (hb:Base b) : Odd b := by
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem base_coprime (b p:ℕ) (hb:Base b) (hp:p.Prime) (hp11:11≤p) : b.Coprime p := by
  have cop (q:ℕ) (hq:q.Prime) (h:q<11) : q.Coprime p :=
    (Nat.coprime_primes hq hp).mpr (by omega)
  have hc : Nat.Coprime 105 p :=
    ((cop 3 (by decide) (by decide)).mul_left (cop 5 (by decide) (by decide))).mul_left
      (cop 7 (by decide) (by decide))
  exact (hc.pow_left 2).coprime_dvd_left (base_dvd b hb)

theorem factor_small {m:ℕ} [NeZero m] (ho:Odd m) (hex:SmallExcess m) :
    ∃ b:ℕ,∃ S:Finset ℕ,Base b ∧ (∀ p∈S,p.Prime ∧ 11≤p) ∧ m=b*∏ p∈S,p := by
  let S:=m.primeFactors.filter (fun p=>¬p<11)
  let b:=excess m*(∏ p∈m.primeFactors with p<11,p)
  have hb:Base b:=small_base_all ho hex
  have hp (p:ℕ) (h:p∈S) : p.Prime ∧ 11≤p := by
    obtain ⟨hm,hle⟩:=mem_filter.mp h
    exact ⟨(Nat.mem_primeFactors.mp hm).1,le_of_not_gt hle⟩
  have ha : radical m=(∏ p∈m.primeFactors with p<11,p)*∏ p∈S,p :=
    (prod_filter_mul_prod_filter_not m.primeFactors (· < 11) (fun p=>p)).symm
  refine ⟨b,S,hb,hp,?_⟩
  calc
    m=excess m*radical m := (excess_mul_radical m).symm
    _=b*∏ p∈S,p := by rw [ha]; simp [b,mul_assoc]

#print axioms factor_small
end WheelPuncturedBaseRouting
