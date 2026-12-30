import CyclePilotPrimePowerPhysical
import CyclePilotHarmonicMask

/-! A harmonic split mask whose coefficients at duplicate top orbits
one and two are exactly equal, independently of the lower odd field. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotPrimePowerPhysical
variable {K : Type*} [Field K]

theorem flat_coeff (h : ℕ) (hh : 5≤h) (a : K) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ c : ℕ→K, (∀ i,c i≠0) ∧ c 1=1 ∧ c 2=1 ∧
      (∑ i∈range h,c (i+1))= -1 := by
  obtain ⟨k,hk⟩ : ∃k,h=k+2 := ⟨h-2,by omega⟩
  subst h
  obtain ⟨f,hf,hfs⟩ := CyclePilotHarmonicMask.nonzeroSum 0 a ha0 ha1 (-1-(k:K))
  let c : ℕ→K := fun r=>if r=k+1 then f 0 else if r=k+2 then f 1 else 1
  refine ⟨c,?_,?_,?_,?_⟩
  · intro i
    unfold c
    split_ifs <;> first | exact hf _ | exact one_ne_zero
  · unfold c; rw [if_neg (by omega),if_neg (by omega)]
  · unfold c; rw [if_neg (by omega),if_neg (by omega)]
  · rw [sum_range_succ,sum_range_succ]
    have hc : ∑ i∈range k,c (i+1)=(k:K) := by
      calc
        _ = ∑ _i∈range k,(1:K) := by
          apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          unfold c; rw [if_neg (by omega),if_neg (by omega)]
        _ = _ := by simp
    rw [hc]
    simp only [c,ite_true,show k+1+1=k+2 by omega,show k+2≠k+1 by omega,if_false]
    have he : f 0+f 1= -1-(k:K) := by
      change (∑ i : Fin 2,f i)= -1-(k:K) at hfs
      rwa [Fin.sum_univ_two] at hfs
    linear_combination he

theorem top_flat_mask (h : ℕ) (hh : 5≤h) (a : K) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ A : ZMod (2*h+1)→K, A 0=1 ∧ (∑ x,A x)=0 ∧
      (∀ x,x≠0 → (A x≠0 ∧ A (-x)=0) ∨ (A x=0 ∧ A (-x)≠0)) ∧
      ∀ x, representative x=1 ∨ representative x=2 →
        (A x=1 ∧ A (-x)=0) ∨ (A x=0 ∧ A (-x)=1) := by
  obtain ⟨c,hcn,hc1,hc2,hcs⟩ := flat_coeff h hh a ha0 ha1
  let A : ZMod (2*h+1)→K := fun x=>if x.val=0 then 1 else if x.val≤h then c x.val else 0
  have hA0 : A 0=1 := by simp [A]
  have hn (x : ZMod (2*h+1)) (hx : x≠0) : (-x).val=2*h+1-x.val := by
    rw [val_neg_reflect]
    unfold CyclePilotReduction.reflectExponent
    rw [if_neg (fun h=>hx (ZMod.val_injective _ (h.trans ZMod.val_zero.symm)))]
  have hxn (x : ZMod (2*h+1)) (hx : x≠0) : x.val≠0 := by
    intro he
    exact hx (ZMod.val_injective _ (he.trans ZMod.val_zero.symm))
  refine ⟨A,hA0,?_,?_,?_⟩
  · calc
      _ = ∑ j : Fin (2*h+1), (if j.val=0 then 1 else if j.val≤h then c j.val else 0) :=
        Fintype.sum_equiv (ZMod.finEquiv (2*h+1)).toEquiv.symm _ _ (by intro x; rfl)
      _ = ∑ j∈range (2*h+1), (if j=0 then 1 else if j≤h then c j else 0) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ=>(if j=0 then 1 else if j≤h then c j else 0 : K)) (2*h+1)
      _ = 0 := by
        rw [show 2*h+1=(h+1)+h by omega,sum_range_add,sum_range_succ']
        have he : (∑ j∈range h, (if j+1=0 then 1 else if j+1≤h then c (j+1) else 0))=
            ∑ j∈range h,c (j+1) := by
          apply sum_congr rfl
          intro j hj
          have := mem_range.mp hj
          simp [show j+1≤h by omega]
        have hz : (∑ j∈range h, (if h+1+j=0 then 1 else if h+1+j≤h then c (h+1+j) else 0))=0 := by
          apply sum_eq_zero
          intro j hj
          simp [show h+1+j≠0 by omega,show ¬h+1+j≤h by omega]
        rw [he,hcs,hz]
        simp
  · intro x hx
    have hval := ZMod.val_lt x
    have hx0 := hxn x hx
    have hneg := hn x hx
    by_cases hv: x.val≤h
    · left
      simp [A,hx,hx0,hv,hneg,show 2*h+1-x.val≠0 by omega,show ¬2*h+1-x.val≤h by omega,hcn]
    · right
      simp [A,hx,hx0,hv,hneg,show 2*h+1-x.val≠0 by omega,show 2*h+1-x.val≤h by omega,hcn]
  · intro x hx
    have hval := ZMod.val_lt x
    have hx0 : x≠0 := by
      intro he
      subst x
      simp [representative] at hx
    have hv0 := hxn x hx0
    have hneg := hn x hx0
    unfold representative at hx
    by_cases hv : x.val≤h
    · have hh' : min x.val (2*h+1-x.val)=x.val := min_eq_left (by omega)
      rw [hh'] at hx
      left
      have hcv : c x.val=1 := by rcases hx with h|h <;> simp [h,hc1,hc2]
      simp [A,hx0,hv0,hv,hneg,hcv,show 2*h+1-x.val≠0 by omega,show ¬2*h+1-x.val≤h by omega]
    · have hh' : min x.val (2*h+1-x.val)=2*h+1-x.val := min_eq_right (by omega)
      rw [hh'] at hx
      right
      have hcv : c (2*h+1-x.val)=1 := by rcases hx with h|h <;> simp [h,hc1,hc2]
      simp [A,hx0,hv0,hv,hneg,hcv,show 2*h+1-x.val≠0 by omega,show 2*h+1-x.val≤h by omega]

#print axioms flat_coeff
#print axioms top_flat_mask
end CyclePilotDuplicateTop
