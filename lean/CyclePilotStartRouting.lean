import CyclePilotSmallStartArithmetic
import Mathlib.Data.Nat.GCD.BigOperators

/-! The small-excess mixed starts split into exactly seven small bases
or a least-prime base at least eleven, outside the established 15/21
core families. Additional prime factors are passed to one induction. -/
noncomputable section
namespace CyclePilotStartRouting
open scoped BigOperators
open Finset CyclePilotRadical CyclePilotSmallExcessDouble

variable (P : ∀ (n : ℕ) [NeZero n], Prop)

def Fresh (a m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S,p.Prime ∧ a≤p ∧ m.Coprime p

def SeedFrom (a base : ℕ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : Finset ℕ), Fresh a base S →
    n=base*∏ p∈S,p → P n

structure Starts : Prop where
  s3 : SeedFrom P 11 3
  s5 : SeedFrom P 11 5
  s7 : SeedFrom P 11 7
  s9 : SeedFrom P 11 9
  s25 : SeedFrom P 11 25
  s35 : SeedFrom P 11 35
  s175 : SeedFrom P 11 175
  large : ∀ p : ℕ,p.Prime → 11≤p → SeedFrom P p p

private theorem fixed_seed {n a : ℕ} [NeZero n] (H : SeedFrom P 11 a) (ha : a∣105^2)
    (S : Finset ℕ) (hp : ∀ p∈S,p.Prime ∧ 11≤p) (hn : n=a*∏ p∈S,p) :
    P n := by
  have h : Fresh 11 a S := by
    intro p hmem
    obtain ⟨pp,h11⟩ := hp p hmem
    have cop (q : ℕ) (hq : q.Prime) (h : q<11) : q.Coprime p :=
      (Nat.coprime_primes hq pp).mpr (by omega)
    have hc : Nat.Coprime 105 p :=
      ((cop 3 (by decide) (by decide)).mul_left (cop 5 (by decide) (by decide))).mul_left
        (cop 7 (by decide) (by decide))
    exact ⟨pp,h11,(hc.pow_left 2).coprime_dvd_left ha⟩
  exact H S h hn

private theorem large_seed {n : ℕ} [NeZero n] (hn3 : 3≤n) (Z : Starts P)
    (S : Finset ℕ) (hp : ∀ p∈S,p.Prime ∧ 11≤p)
    (hn : n=∏ p∈S,p) : P n := by
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he] at hn
    omega
  let p := S.min' he
  have hmem : p∈S := S.min'_mem he
  obtain ⟨pp,h11⟩ := hp p hmem
  have hFresh : Fresh p p (S.erase p) := by
    intro q hq
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    exact ⟨(hp q hq').1,S.min'_le q hq',
      (Nat.coprime_primes pp (hp q hq').1).mpr hne.symm⟩
  have hn' : n=p*∏ q∈S.erase p,q := by
    rw [mul_prod_erase _ (fun q : ℕ=>q) hmem,hn]
  exact Z.large p pp h11 (S.erase p) hFresh hn'

theorem of_starts_outside_core (Z : Starts P) {m : ℕ} [NeZero m]
    (ho : Odd m) (hm : 3≤m) (hc : ¬(15∣m ∨ 21∣m))
    (hex : SmallExcess m) : P m := by
  let S := m.primeFactors.filter (fun p=>¬p<11)
  have hp : ∀ p∈S,p.Prime ∧ 11≤p := by
    intro p h
    obtain ⟨hmem,hge⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primeFactors.mp hmem).1,le_of_not_gt hge⟩
  let a := ∏ p∈m.primeFactors with p<11,p
  let b := excess m*a
  have ha : radical m=a*∏ p∈S,p :=
    (prod_filter_mul_prod_filter_not m.primeFactors (· < 11) (fun p=>p)).symm
  have hfac : m=b*∏ p∈S,p := by
    calc
      m=excess m*radical m := (excess_mul_radical m).symm
      _=b*∏ p∈S,p := by rw [ha]; simp [b,mul_assoc]
  have hsmall : b=1 ∨ b=3 ∨ b=5 ∨ b=7 ∨ b=9 ∨ b=25 ∨ b=35 ∨ b=175 :=
    small_base ho hc hex
  rcases hsmall with h|h|h|h|h|h|h|h <;> rw [h] at hfac
  · exact large_seed P hm Z S hp (by simpa only [one_mul] using hfac)
  · exact fixed_seed P Z.s3 (by decide) S hp hfac
  · exact fixed_seed P Z.s5 (by decide) S hp hfac
  · exact fixed_seed P Z.s7 (by decide) S hp hfac
  · exact fixed_seed P Z.s9 (by decide) S hp hfac
  · exact fixed_seed P Z.s25 (by decide) S hp hfac
  · exact fixed_seed P Z.s35 (by decide) S hp hfac
  · exact fixed_seed P Z.s175 (by decide) S hp hfac

#print axioms of_starts_outside_core
end CyclePilotStartRouting
