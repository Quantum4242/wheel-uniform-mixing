import CyclePilotOddAxisPhysical

/-! Linear-size finite odd-cycle certificate checker. Packed digits encode
one label per reflection orbit and an inverse table. No quadratic search
for label collisions is trusted: the inverse identity is checked directly. -/
namespace CyclePilotPackedOdd
open Finset CyclePilotAxis CyclePilotProjection
variable {N M : ℕ} [NeZero N] [NeZero M]

def entry (width data j : ℕ) : ℕ := (data >>> (width*j)) % 2^width

def distance (j : ZMod N) : ℕ := min j.val (N-j.val)

def label (width data : ℕ) (j : ZMod N) : ZMod M :=
  (entry width data (distance j) : ZMod M)

theorem distance_reflect (j : ZMod N) : distance (-j)=distance j := by
  unfold distance
  rw [ZMod.neg_val]
  split_ifs with hj
  · simp [hj]
  · rw [Nat.sub_sub_self (ZMod.val_le j),min_comm]

theorem distance_separates (x y : ZMod N) (he : distance x=distance y) :
    y=x ∨ y= -x := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold distance at he
  have hv : y.val=x.val ∨ y.val=N-x.val := by
    by_cases h₁ : x.val ≤ N-x.val
    · rw [min_eq_left h₁] at he
      by_cases h₂ : y.val ≤ N-y.val
      · rw [min_eq_left h₂] at he
        exact Or.inl he.symm
      · rw [min_eq_right (by omega : N-y.val ≤ y.val)] at he
        exact Or.inr (by omega)
    · rw [min_eq_right (by omega : N-x.val ≤ x.val)] at he
      by_cases h₂ : y.val ≤ N-y.val
      · rw [min_eq_left h₂] at he
        exact Or.inr he.symm
      · rw [min_eq_right (by omega : N-y.val ≤ y.val)] at he
        exact Or.inl (by omega)
  rcases hv with hv|hv
  · exact Or.inl (ZMod.val_injective N hv)
  · right
    apply ZMod.val_injective N
    rw [ZMod.neg_val]
    split_ifs with hx0
    · have hxz : x.val=0 := by simp [hx0]
      omega
    · exact hv

theorem finiteUniform (hn : 3≤N) (ho : Odd N) (hm : 1<M) (hmn : M<N)
    (width data invWidth invData : ℕ)
    (hdecode : ∀ j : ZMod N, entry invWidth invData (label (M:=M) width data j).val = distance j)
    (hf : ∀ p : ℕ, p.Prime → p∣N → ∀ j : ZMod N,
      ∑ l : Fin p,label (M:=M) width data (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/N := by
  apply finiteUniform_odd_reflection_label hn ho (label (M:=M) width data)
  · intro v hv
    apply real_relation_all_orders (by omega) v (label (M:=M) width data) hv
    · intro j
      simp [label,distance_reflect]
    · exact hf
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero ho j hj)
  · intro x y h
    have hd : distance x=distance y := by
      rw [← hdecode x, ← hdecode y, h]
    exact distance_separates x y hd
  · rw [ZMod.card]
    exact hm
  · rw [ZMod.card]
    exact hmn

#print axioms distance_reflect
#print axioms distance_separates
#print axioms finiteUniform
end CyclePilotPackedOdd
