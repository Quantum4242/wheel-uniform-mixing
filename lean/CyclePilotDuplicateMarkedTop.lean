import CyclePilotDuplicateTopMarker
import CyclePilotMarkedTernaryRepair

/-! Exact combined top marker: separates the sole duplicate reflection
pair and both ternary repair center-obstructions simultaneously. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotDuplicateTop
open CyclePilotEightfoldNarrow CyclePilotPrimePowerPhysical

theorem marked_top_exists (h : ℕ) [Fact (Nat.Prime (2*h+1))] (hh : 5≤h) :
    ∃ (g : ZMod (2*h+1)→ZMod (2*h+1)) (w : ZMod (2*h+1)→ZMod 3),
      (∑ x,g x)=0 ∧ (∑ x,w x)=0 ∧ (∀ x,w x≠0) ∧
      (∀ x y,(g x,w x)=(g y,w y) ↔ x=y ∨ x= -y) ∧
      (∀ x y,g x≠ -g y) ∧
      (∀ x,g 0=(-2:ℤ) • g x → w 0≠w x) ∧
      (∀ x,g 0=(2:ℤ) • g x → w 0≠ -w x) := by
  obtain ⟨g,hgs,hg0,hge,hgn,hga⟩ := top_exists h hh
  let c : ZMod (2*h+1) := (h:ℕ)
  have hc : representative c=h := rep_small h le_rfl
  let t : ZMod 3 := if g 0=(-2:ℤ) • g c then -1 else 1
  have ht : t≠0 := by unfold t; split_ifs <;> decide
  obtain ⟨w,hws,hwn,hwr,hw0,hw1,hw2,hwh⟩ := marker_exists h hh t ht
  refine ⟨g,w,hgs,hws,hwn,?_,hgn,?_,?_⟩
  · intro x y
    constructor
    · intro he
      rcases (hge x y).mp (congrArg Prod.fst he) with h|h|h
      · exact representative_eq_reflect_pair x y h
      · have hw := congrArg Prod.snd he
        rw [hw1 x h.1,hw2 y h.2] at hw
        exact False.elim ((by decide : (1:ZMod 3)≠ -1) hw)
      · have hw := congrArg Prod.snd he
        rw [hw2 x h.1,hw1 y h.2] at hw
        exact False.elim ((by decide : (-1:ZMod 3)≠1) hw)
    · intro he
      rcases he with rfl|he
      · rfl
      · rw [he]
        apply Prod.ext
        · exact (hge _ _).mpr (Or.inl (rep_neg y))
        · exact (hwr y)
  · intro x he
    have hx := hga x (Or.inr he)
    have hgxc : g x=g c := (hge x c).mpr (Or.inl (hx.trans hc.symm))
    have hec : g 0=(-2:ℤ) • g c := by rwa [hgxc] at he
    rw [hw0,hwh x hx]
    rw [show t= -1 from if_pos hec]
    decide
  · intro x he
    have hx := hga x (Or.inl he)
    have hgxc : g x=g c := (hge x c).mpr (Or.inl (hx.trans hc.symm))
    have hec : g 0=(2:ℤ) • g c := by rwa [hgxc] at he
    have hn : g 0≠(-2:ℤ) • g c := by
      intro hn
      apply hgn 0 0
      calc
        g 0=(-2:ℤ) • g c := hn
        _ = -((2:ℤ) • g c) := by rw [← neg_smul]
        _ = -g 0 := congrArg Neg.neg hec.symm
    rw [hw0,hwh x hx]
    rw [show t=1 from if_neg hn]
    decide

#print axioms marked_top_exists
end CyclePilotDuplicateTop
