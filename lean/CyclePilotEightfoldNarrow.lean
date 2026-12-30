import CyclePilotEightfoldSmall
import CyclePilotNarrowCentral
noncomputable section
namespace CyclePilotEightfoldNarrow
open scoped BigOperators
open Finset CyclePilotEightfoldMasks CyclePilotEightfoldSmall
variable {h : ℕ}
local notation "p" => (2*h+1)
local notation "B" => (ZMod p×ZMod 3)
def top (hp : Nat.Prime p) (hh : 2≤h) : Top h B := by
  classical
  have hex : ∃ C : ZMod p→B, (∀ a,C (-a)=C a) ∧
      (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧ (∀ a b,C a≠ -C b) ∧
      (∀ a,(C a).2≠0) ∧ ∑ a,C a=0 := by
    by_cases h2 : h=2
    · subst h; exact central_exists5
    · exact central_exists hp (by omega)
  let C := Classical.choose hex
  obtain ⟨hCr,hCe,hCn,hC0,hCs⟩ := Classical.choose_spec hex
  have hsumP : ∑ a : ZMod p,a=0 := by
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    have h2 : (2:ZMod p)≠0 := by
      intro hzero
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
    have he : (∑ a : ZMod p,a) = ∑ a : ZMod p,-a :=
      Fintype.sum_equiv (Equiv.neg _) _ _ (by intro a; simp)
    rw [sum_neg_distrib] at he
    have hzero : (2:ZMod p)*(∑ a : ZMod p,a)=0 := by linear_combination he
    exact (mul_eq_zero.mp hzero).resolve_left h2
  refine {
    C := C
    U := fun a => (a,mask a)
    S := fun a => (a,0)
    C_reflect := hCr
    C_eq := hCe
    C_ne_neg := hCn
    U_inj := fun _ _ he => congrArg Prod.fst he
    S_inj := fun _ _ he => congrArg Prod.fst he
    S_neg := by simp
    S_zero := rfl
    C_ne_S := fun a b he => hC0 a (congrArg Prod.snd he)
    U_ne_S := fun a b he => mask_nonzero a (congrArg Prod.snd he)
    C_sum := hCs
    U_sum := ?_
    S_sum := ?_
  }
  · apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero]
      exact hsumP
    · simp [Prod.snd_sum,mask_sum (by omega : 3≤p)]
  · apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero]
      exact hsumP
    · simp [Prod.snd_sum]

#print axioms top
end CyclePilotEightfoldNarrow
