import CyclePilotTupleMask

/-! Ratio-constrained harmonic mask coefficients and one-coordinate extension. -/
noncomputable section
namespace CyclePilotRatioMask
open Finset CyclePilotHarmonicMask CyclePilotTuple
variable {F : Type*} [Field F]

theorem coefficient_pair (h : ℕ) (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ c d : Fin (h+2)→F,
      (∑ i,c i) = -1 ∧ (∑ i,d i)=0 ∧ (∀ i,c i≠0) ∧ (∀ i,d i≠0) ∧
      ∀ i,d i=r*c i ∨ d i=r⁻¹*c i := by
  classical
  have hd : r^2-1≠0 := by
    intro h
    have he : r^2=(1:F)^2 := by linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact hr1 he
    · exact hrn he
  let C : F := 1/(r^2-1)
  let D : F := -r^2/(r^2-1)
  have hC : C≠0 := div_ne_zero one_ne_zero hd
  have hD : D≠0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hr0)) hd
  have hCD : C+D = -1 := by dsimp [C,D]; field_simp; ring
  have hRD : r*C+r⁻¹*D=0 := by dsimp [C,D]; field_simp; ring
  have hn : ∃ g : Fin (h+1)→F, (∀ i,g i≠0) ∧ (∑ i,g i)=D := by
    cases h with
    | zero => exact ⟨fun _=>D,fun _=>hD,by simp⟩
    | succ h => exact nonzeroSum h r hr0 hr1 D
  obtain ⟨g,hg,hgs⟩ := hn
  let c : Fin (h+2)→F := Fin.cons C g
  let d : Fin (h+2)→F := Fin.cons (r*C) (fun i=>r⁻¹*g i)
  refine ⟨c,d,?_,?_,?_,?_,?_⟩
  · dsimp [c]
    rw [Fin.sum_univ_succ]
    simpa [hgs] using hCD
  · dsimp [d]
    rw [Fin.sum_univ_succ]
    simpa [← mul_sum,hgs] using hRD
  · intro i; refine Fin.cases ?_ (fun j=>?_) i
    · exact hC
    · exact hg j
  · intro i; refine Fin.cases ?_ (fun j=>?_) i
    · exact mul_ne_zero hr0 hC
    · exact mul_ne_zero (inv_ne_zero hr0) (hg j)
  · intro i; refine Fin.cases ?_ (fun j=>?_) i
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem ratio_extend {X : Type*} {h : ℕ} (o : X→Bool) (A B : X→F)
    (neg : X→X) (z : X) (hneg : Function.Involutive neg) (hz : neg z=z)
    (ho0 : o z=true) (ho : ∀ x,x≠z → o (neg x)= !(o x))
    (hA : ∀ x,A x≠0 ↔ o x=true) (hB : ∀ x,B x≠0 ↔ o x=false)
    (r : F) (hr : r≠0) (c d : Fin h→F)
    (hcd : ∀ i,d i=r*c i ∨ d i=r⁻¹*c i)
    (hR : ∀ x,x≠z → B (neg x)=r*A x ∨ B (neg x)=r⁻¹*A x)
    (x : X) (b : Axis h) (hx : (x,b)≠(z,none)) :
    minus A B c d (neg x) (CyclePilotTriangular.axisRef b)=r*plus A B c d x b ∨
    minus A B c d (neg x) (CyclePilotTriangular.axisRef b)=r⁻¹*plus A B c d x b := by
  rcases b with _|⟨a,i⟩
  · exact hR x (fun h=>hx (by rw [h]))
  cases a
  · simp [CyclePilotTriangular.axisRef,plus,minus]
  · simp only [CyclePilotTriangular.axisRef,plus,minus,Bool.not_true]
    by_cases h0:x=z
    · subst x
      have hB0 : B z=0 := by have h := hB z; simp [ho0] at h; exact h
      rw [hz,hB0,mul_zero,add_zero,mul_zero,add_zero]
      rcases hcd i with h|h
      · left; rw [h]; ring
      · right; rw [h]; ring
    · have hneg0 : neg x≠z := fun hh=>h0 (by rw [← hneg x,hh,hz])
      cases hx' : o x
      · have hAx : A x=0 := by have h:=hA x; simp [hx'] at h; exact h
        have hBn : B (neg x)=0 := by have hh:=hB (neg x); simp [ho x h0,hx'] at hh; exact hh
        simp only [hAx,hBn,mul_zero,zero_add,add_zero]
        rcases hR (neg x) hneg0 with hh|hh
        · rw [hneg x] at hh
          right
          rw [hh]
          field_simp [hr] <;> ring
        · rw [hneg x] at hh
          left
          rw [hh]
          field_simp [hr] <;> ring
      · have hBx : B x=0 := by have h:=hB x; simp [hx'] at h; exact h
        have hAn : A (neg x)=0 := by have hh:=hA (neg x); simp [ho x h0,hx'] at hh; exact hh
        simp only [hBx,hAn,mul_zero,zero_add,add_zero]
        rcases hR x h0 with hh|hh
        · left; rw [hh]; ring
        · right; rw [hh]; ring

#print axioms ratio_extend
#print axioms coefficient_pair
end CyclePilotRatioMask
