import CyclePilotInvariantMasks
import CyclePilotDuplicateSigma
import CyclePilotDuplicateTopFlatMask

/-! On the largest axis the two exchanged positive digits have the
same coefficient. Both complementary half-masks then respect the swap. -/
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotTuple CyclePilotPrimePowerPhysical
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
variable {K : Type*} [Field K]

private theorem half (h : ℕ) (hh : 5≤h) (a : K) (ha0 : a≠0) (ha1 : a≠1) (t : K) :
    ∃ A : ZMod (2*h+1)→K, A 0=t ∧ (∑ x,A x)=0 ∧
      (∀ x, x≠0 → (A x≠0 ↔ x.val≤h)) ∧ ∀x,A (sigma x)=A x := by
  obtain ⟨k,rfl⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
  obtain ⟨f,hf,hs⟩ := CyclePilotHarmonicMask.nonzeroSum 0 a ha0 ha1 (-t-(k:K))
  let c (i : ℕ) := if i=k+1 then f 0 else if i=k+2 then f 1 else 1
  have hcn (i : ℕ) : c i≠0 := by unfold c; split_ifs <;> first | exact hf _ | exact one_ne_zero
  let F (i : ℕ) := if i=0 then t else if i≤k+2 then c i else 0
  let A (x : ZMod (2*(k+2)+1)) := F x.val
  have hpos (i : ℕ) (hi : i∈range k) : F (i+1)=1 := by
    have := mem_range.mp hi
    simp [F,c,show i+1≤k+2 by omega,show i≠k by omega,show i≠k+1 by omega]
  have hneg (i : ℕ) (hi : k+2 < i) : F i=0 := by simp [F,show i≠0 by omega,not_le.mpr hi]
  refine ⟨A,by simp [A,F],?_,?_,?_⟩
  · calc
      _ = ∑ j : Fin (2*(k+2)+1),F j.val :=
        Fintype.sum_equiv (ZMod.finEquiv _).toEquiv.symm _ _ (by intro x; rfl)
      _ = ∑ j∈range (2*(k+2)+1),F j := Fin.sum_univ_eq_sum_range F _
      _ = 0 := by
        rw [show 2*(k+2)+1=(k+2+1)+(k+2) by omega,sum_range_add,
          sum_eq_zero (f:=fun j=>F (k+2+1+j)) (fun j _=>hneg _ (by omega)),
          sum_range_succ',sum_range_succ,sum_range_succ,
          sum_congr (s₂:=range k) rfl hpos]
        have e : f 0+f 1= -t-(k:K) := by
          change (∑ i : Fin 2,f i)=_ at hs
          rwa [Fin.sum_univ_two] at hs
        simp [F,c]
        linear_combination e
  · intro x hx
    by_cases hv : x.val≤k+2 <;> simp [A,F,hx,hv,hcn]
  · have h₁ : (1:ZMod (2*(k+2)+1)).val=1 := by
      simpa using ZMod.val_natCast_of_lt (show 1<2*(k+2)+1 by omega)
    have h₂ : (2:ZMod (2*(k+2)+1)).val=2 := by
      simpa using ZMod.val_natCast_of_lt (show 2<2*(k+2)+1 by omega)
    have he : A 1=A 2 := by
      rw [show A 1=F 1 by simp [A,h₁],show A 2=F 2 by simp [A,h₂]]
      exact (hpos 0 (mem_range.mpr (by omega))).trans (hpos 1 (mem_range.mpr (by omega))).symm
    have hn : A (-1)=A (-2) := by
      unfold A
      rw [val_neg_reflect,val_neg_reflect,h₁,h₂]
      unfold CyclePilotReduction.reflectExponent
      rw [ite_eq_right (by decide),ite_eq_right (by decide),hneg _ (by omega),hneg _ (by omega)]
    intro x
    unfold sigma
    split_ifs <;> first | rfl | subst x; first | exact he | exact he.symm | exact hn | exact hn.symm

def swapTop (h : ℕ) [Fact (Nat.Prime (2*h+1))] :
    Tuple [⟨2*h+1,Fact.out⟩] → Tuple [⟨2*h+1,Fact.out⟩] := fun x=>(sigma x.1,())

theorem mask_seed (h : ℕ) [Fact (Nat.Prime (2*h+1))] (hh : 5≤h)
    (a : K) (ha0 : a≠0) (ha1 : a≠1) :
    Nonempty (InvariantMasks [⟨2*h+1,Fact.out⟩] (swapTop h) K) := by
  classical
  obtain ⟨A,hA0,hAs,hA,hAσ⟩ := half h hh a ha0 ha1 1
  obtain ⟨B,hB0,hBs,hB,hBσ⟩ := half h hh a ha0 ha1 0
  let q : PrimeNat := ⟨2*h+1,Fact.out⟩
  have flip (x : ZMod (2*h+1)) (hx : x≠0) : (-x).val≤h ↔ ¬x.val≤h := by
    rw [val_neg_reflect]
    unfold CyclePilotReduction.reflectExponent
    rw [ite_eq_right (fun he=>hx (ZMod.val_injective _ (he.trans ZMod.val_zero.symm)))]
    omega
  let o : Tuple [q]→Bool := fun x=>decide (A x.1≠0)
  refine ⟨⟨o,fun x=>A x.1,fun x=>B (-x.1),?_,hA0,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change decide (A 0≠0)=true
    simp [hA0]
  · rintro ⟨x,⟨⟩⟩ hx
    have hn : x≠0 := by rintro rfl; exact hx rfl
    change decide (A (-x)≠0)= !decide (A x≠0)
    by_cases hle : x.val≤h <;> simp [hA _ (neg_ne_zero.mpr hn),hA x hn,flip x hn,hle]
  · intro x; simp [o]
  · rintro ⟨x,⟨⟩⟩
    change B (-x)≠0 ↔ decide (A x≠0)=false
    by_cases hn : x=0
    · subst x; simp [hB0,hA0]
    · rw [hB _ (neg_ne_zero.mpr hn),flip x hn,decide_eq_false_iff_not,hA _ hn]
  · exact ⟨fun _=>hAs,fun _=>trivial⟩
  · exact ⟨fun _=>(Equiv.sum_comp (Equiv.neg _) B).trans hBs,fun _=>trivial⟩
  · intro x; simp [o,swapTop,hAσ]
  · exact fun x=>hAσ x.1
  · intro x
    change B (-sigma x.1)=B (-x.1)
    rw [← sigma_reflect h hh,hBσ]

#print axioms mask_seed
end CyclePilotDuplicateTop
