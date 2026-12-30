import CyclePilotCoreBudgetStep
import Mathlib.Data.Nat.GCD.BigOperators

/-! The real law and its inverse-square credit travel together. The bracket
7,9 suffices on the full closed tail interval. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget
variable {m n : ℕ} [NeZero m] [NeZero n]

def Fresh (a m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p∈S,p.Prime ∧ a≤p ∧ m.Coprime p

private theorem with_credit (hm : 1155≤m) (ho : Odd m)
    (H : Budget m (15/2) ∅) (S : Finset ℕ) (hs : Fresh 103 m S)
    (hn : n=m*∏ p∈S,p) :
    ∃ ρ, TailState m S n ρ ∧ Odd n ∧ Budget n ρ ∅ := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    simp only [prod_empty,mul_one] at hn
    subst n
    exact ⟨_,tail_start _ (by exact_mod_cast hm),ho,H⟩
  | @insert p T hnew ih =>
    obtain ⟨hp,hp103,hcop⟩ := hs p (mem_insert_self p T)
    have ht : Fresh 103 m T := fun q hq=>hs q (mem_insert_of_mem hq)
    let u := m*∏ q∈T,q
    have hu : 0<u := Nat.mul_pos (by omega)
      (Finset.prod_pos fun q hq=>(ht q hq).1.pos)
    let : NeZero u := ⟨hu.ne'⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨ρ,C,hou,U⟩ := ih ht (n:=u) rfl
    have he : n=u*p := by rw [hn,prod_insert hnew, mul_comm p, ←mul_assoc]
    clear hn
    have hc : u.Coprime p := hcop.mul_left (Nat.coprime_prod_left_iff.mpr (by
      intro q hq
      exact (Nat.coprime_primes (ht q hq).1 hp).mpr (by rintro rfl; contradiction)))
    have hu1 : 1<u := by
      have h : (1155:ℚ)≤u := C.start_large.trans C.order_large
      exact_mod_cast (show (1:ℚ)<u by linarith)
    have hr := C.lower
    have hr' := C.cap
    have hpR : (103:ℚ)≤p := by exact_mod_cast hp103
    have hμ := (meanInterval (p:ℚ) ρ 7 9 (by linarith) hr' (by linarith)).2
    have D := tail_mean_step _ _ _ 7 9 T C p hp hp103 hnew (by norm_num)
      (by linarith) hr' (by norm_num) (by norm_num)
    have V := U.step (k:=3) (Q:=∅) hu1 hou (Or.inr rfl) hp (by omega) hc
      (by decide) (by omega) (by norm_num; linarith) (by norm_num; exact hr')
      (by norm_num; linarith) (by simp) (by simp)
    subst n
    rw [Nat.cast_mul]
    exact ⟨_,D,hou.mul (hp.odd_of_ne_two (by omega)),
      by norm_num at V; exact V⟩

theorem Budget.tail (H : Budget m (15/2) ∅) (hm : 1155≤m) (ho : Odd m)
    (S : Finset ℕ) (hs : Fresh 103 m S) (hn : n=m*∏ p∈S,p) :
    Budget n 9 ∅ := by
  obtain ⟨ρ,C,hon,U⟩ := with_credit hm ho H S hs hn
  exact U.weaken hon (by simp) (by linarith [C.lower]) C.cap

#print axioms Budget.tail
end CyclePilotCoreEnvelope
