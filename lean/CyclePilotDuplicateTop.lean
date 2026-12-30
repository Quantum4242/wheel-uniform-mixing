import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Units

/-! Weighted subset-sum for the duplicate reflection orbit. The weights are
4,3,4,5,...; the initial 4 is a pair of identical signed twos. -/
open scoped BigOperators
namespace CyclePilotDuplicateTop
open Finset

def weight (i : ℕ) : ℕ := if i=0 then 4 else i+2
def total (n : ℕ) : ℕ := ∑ i∈range n,weight i

theorem total_succ (n : ℕ) : total (n+1)=total n+weight n := by
  simp [total,sum_range_succ]

theorem total_bound (n : ℕ) (hn : 5≤n) : 2*n+8≤total n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h5 : 5≤n
    · rw [total_succ]
      have h := ih h5
      simp [weight,show n≠0 by omega]
      omega
    · have he : n=4 := by omega
      subst n
      decide

theorem subset_sum (n u : ℕ) (hn : 5≤n) (hu : 3≤u)
    (hu' : u≤total n-3) :
    ∃ A : Finset ℕ,A⊆range n ∧ ∑ i∈A,weight i=u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases h5 : 5≤n
    · have hT := total_bound n h5
      have hw : weight n=n+2 := by simp [weight,show n≠0 by omega]
      by_cases hl : u≤total n-3
      · obtain ⟨A,hA,hs⟩ := ih u h5 hu hl
        exact ⟨A,hA.trans (range_mono (by omega)),hs⟩
      · have huv : 3≤u-weight n := by omega
        have hu'' : u-weight n≤total n-3 := by rw [total_succ] at hu'; omega
        obtain ⟨A,hA,hs⟩ := ih (u-weight n) h5 huv hu''
        have hnot : n∉A := fun h=>not_lt_of_ge le_rfl (mem_range.mp (hA h))
        refine ⟨insert n A,?_,?_⟩
        · intro a ha
          rcases mem_insert.mp ha with rfl|ha
          · simp
          · exact range_mono (by omega : n≤n+1) (hA ha)
        · rw [sum_insert hnot,hs]
          omega
    · have he : n=4 := by omega
      subst n
      change u≤19 at hu'
      interval_cases u
      · exact ⟨{1},by decide,by decide⟩
      · exact ⟨{0},by decide,by decide⟩
      · exact ⟨{3},by decide,by decide⟩
      · exact ⟨{4},by decide,by decide⟩
      · exact ⟨{0,1},by decide,by decide⟩
      · exact ⟨{0,2},by decide,by decide⟩
      · exact ⟨{0,3},by decide,by decide⟩
      · exact ⟨{0,4},by decide,by decide⟩
      · exact ⟨{0,1,2},by decide,by decide⟩
      · exact ⟨{0,1,3},by decide,by decide⟩
      · exact ⟨{0,2,3},by decide,by decide⟩
      · exact ⟨{0,2,4},by decide,by decide⟩
      · exact ⟨{0,3,4},by decide,by decide⟩
      · exact ⟨{0,1,2,3},by decide,by decide⟩
      · exact ⟨{0,1,2,4},by decide,by decide⟩
      · exact ⟨{0,1,3,4},by decide,by decide⟩
      · exact ⟨{0,2,3,4},by decide,by decide⟩

theorem selected_sign_sum (h : ℕ) [Fact (Nat.Prime (2*h+1))] (hh : 5≤h) :
    ∃ A : Finset ℕ,A⊆range (h-1) ∧
      (1:ZMod (2*h+1))+2*((total (h-1):ℕ):ZMod (2*h+1))-
        4*((∑ i∈A,weight i:ℕ):ZMod (2*h+1))=0 := by
  by_cases h5 : h=5
  · subst h
    refine ⟨{0,1,2},by decide,?_⟩
    norm_num [total,weight,Finset.sum_range_succ]
    exact ZMod.natCast_self 11
  have h6 : 6≤h := by omega
  have h4 : (4:ZMod (2*h+1))≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 4 (2*h+1)).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<4) hd
    omega
  let t : ZMod (2*h+1) := ((1:ZMod (2*h+1))+2*((total (h-1):ℕ):ZMod (2*h+1)))/(4:ZMod (2*h+1))
  let a : ZMod (2*h+1) := t-3
  let u := a.val+3
  have hu : 3≤u := by dsimp [u]; omega
  have ht := total_bound (h-1) (by omega)
  have hv := ZMod.val_lt a
  have hu' : u≤total (h-1)-3 := by dsimp [u]; omega
  obtain ⟨A,hA,hAs⟩ := subset_sum (h-1) u (by omega) hu hu'
  refine ⟨A,hA,?_⟩
  rw [hAs]
  have he : (u:ZMod (2*h+1))=t := by
    dsimp [u]
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    dsimp [a]
    ring
  rw [he]
  dsimp [t]
  field_simp [h4] <;> ring

#print axioms subset_sum
#print axioms selected_sign_sum
end CyclePilotDuplicateTop
