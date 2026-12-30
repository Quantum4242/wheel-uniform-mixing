import CyclePilotNarrowCentral
import CyclePilotDuplicateTopLabel

/-! Ternary marker for the fixed duplicate orbits 1,2 and the
unique possible doubled-center collision orbit h. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotEightfoldNarrow CyclePilotPrimePowerPhysical

theorem marker_exists (h : ℕ) (hh : 5≤h) (t : ZMod 3) (ht : t≠0) :
    ∃ w : ZMod (2*h+1)→ZMod 3,
      (∑ x,w x)=0 ∧ (∀ x,w x≠0) ∧ (∀ x,w (-x)=w x) ∧ w 0=1 ∧
      (∀ x,representative x=1 → w x=1) ∧
      (∀ x,representative x=2 → w x= -1) ∧
      (∀ x,representative x=h → w x=t) := by
  classical
  obtain ⟨k,hk⟩ : ∃ k,h=k+5 := ⟨h-5,by omega⟩
  subst h
  let last : Fin (k+3) := ⟨k+2,by omega⟩
  obtain ⟨f,hf,hfl,hfs⟩ := pinnedSum (k+3) (by omega) last t ht (1:ZMod 3)
  let F : Fin (k+5)→ZMod 3 := Fin.cons 1 (Fin.cons (-1) f)
  have hF (j : Fin (k+5)) : F j≠0 := by
    refine Fin.cases (motive:=fun j=>F j≠0) (by simp [F]) (fun j=>?_ ) j
    refine Fin.cases (motive:=fun j=>F j.succ≠0) (by simp [F]) (fun z=>?_ ) j
    simpa [F] using hf z
  have hFs : ∑ j,F j=1 := by
    rw [Fin.sum_univ_succ,show F 0=1 by rfl]
    change 1+∑ j : Fin (k+4),(Fin.cons (-1) f) j=1
    rw [Fin.sum_univ_succ]
    simp [hfs]
  let g : ℕ→ZMod 3 := fun r=>if hr : 0<r ∧ r≤k+5 then F ⟨r-1,by omega⟩ else 1
  have hg (r : ℕ) : g r≠0 := by
    unfold g
    split_ifs
    · exact hF _
    · decide
  have hg0 : g 0=1 := by simp [g]
  have hg1 : g 1=1 := by simp [g,F]
  have hg2 : g 2= -1 := by
    change (if hr : 0<2 ∧ 2≤k+5 then F ⟨2-1,by omega⟩ else 1)= -1
    rw [dif_pos (by omega)]
    rfl
  have hgh : g (k+5)=t := by
    have hL : (⟨k+5-1,by omega⟩:Fin (k+5))=last.succ.succ := by
      apply Fin.ext
      dsimp [last]
    unfold g
    rw [dif_pos (by omega)]
    rw [hL]
    simpa [F] using hfl
  have hgs : ∑ j∈range (k+5),g (j+1)=1 := by
    rw [← hFs,← Fin.sum_univ_eq_sum_range (fun j=>g (j+1)) (k+5)]
    apply sum_congr rfl
    intro j hj
    have hj' := j.isLt
    unfold g
    rw [dif_pos (by omega)]
    congr
  let w : ZMod (2*(k+5)+1)→ZMod 3 := fun x=>g (representative x)
  refine ⟨w,?_,fun x=>hg _,?_,?_,?_,?_,?_⟩
  · change ∑ x : ZMod (2*(k+5)+1),g (representative x)=0
    rw [rep_sum,hg0,hgs]
    decide
  · intro x
    simp [w,rep_neg]
  · simpa [w,representative] using hg0
  · intro x hx
    simpa [w,hx] using hg1
  · intro x hx
    simpa [w,hx] using hg2
  · intro x hx
    simpa [w,hx] using hgh

#print axioms marker_exists
end CyclePilotDuplicateTop
