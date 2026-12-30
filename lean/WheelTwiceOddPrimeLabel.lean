import WheelPrime

noncomputable section
namespace WheelTwiceOddPrimeLabel
open scoped BigOperators
open Finset CyclePilotPrimePowerPhysical CyclePilotAxis WheelCycleLift WheelOddFamilies CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotProjection
set_option maxHeartbeats 1000000
variable {p:ℕ} [NeZero p]

/-- Translating the complete reflection-class list makes its prime
fibre sum zero, without sacrificing separation at the central index.
The group size p−2 is strictly below the twice-odd wheel budget p−1. -/
theorem complete_label (hp:p.Prime) (hp5:5≤p) :
    ∃ (_ : NeZero (p-2)) (f:ZMod p→ZMod (p-2)),
      sound lam f ∧ ∀ i j, f i=f j→lam i=lam j := by
  classical
  letI : NeZero (p-2) := ⟨by omega⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hcard : Odd (Fintype.card (ZMod (p-2))) := by
    rw [ZMod.card]
    obtain ⟨h,hh⟩:=ho
    exact ⟨h-1,by omega⟩
  let g : ZMod p→ZMod (p-2) := fun j=>(representative j:ℕ)
  obtain ⟨a,ha⟩:=odd_card_half hcard (-(∑ j,g j))
  let f : ZMod p→ZMod (p-2) := fun j=>g j+a
  have hpa : (p:ℕ) • a=(2:ℤ) • a := by
    calc
      p • a = (p-2+2:ℕ) • a := congrArg (fun k:ℕ=>k • a) (by omega)
      _ = (p-2:ℕ) • a + (2:ℕ) • a := add_nsmul _ _ _
      _ = (2:ℤ) • a := by
        have hz : (p-2:ℕ) • a=0 := by
          rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
        rw [hz,zero_add]
        simp [two_nsmul,two_zsmul]
  have hf0 : ∑ j,f j=0 := by
    simp only [f,sum_add_distrib,sum_const,card_univ,ZMod.card]
    rw [hpa,ha,add_neg_cancel]
  have hs (j:ZMod p) : f (-j)=f j := by
    have hrep : representative (-j)=representative j := by
      by_cases h:j=0
      · simp [h]
      · have hv:j.val≠0 := fun h'=>h ((ZMod.val_eq_zero j).mp h')
        have hv' := ZMod.val_lt j
        rw [representative,representative,val_neg_reflect]
        simp only [CyclePilotReduction.reflectExponent,if_neg hv]
        rw [show p-(p-j.val)=j.val by omega,min_comm]
    simp [f,g,hrep]
  have hf (l:ℕ) (hl:l.Prime) (hd:l∣p) (j:ZMod p) :
      ∑ k:Fin l,f (j+(k:ℕ) • ((p/l:ℕ):ZMod p))=0 := by
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · exact False.elim (hl.ne_one h)
    subst l
    rw [Nat.div_self hp.pos]
    simp only [Nat.cast_one,nsmul_eq_mul,mul_one]
    have h := (finResidue p).sum_comp (fun a:ZMod p=>f (j+a))
    simp only [finResidue_apply] at h
    rw [h]; change (∑ i, f ((Equiv.addLeft j) i))=0
    rw [Equiv.sum_comp (Equiv.addLeft j) f,hf0]
  refine ⟨inferInstance,f,?_,?_⟩
  · intro w hw
    apply real_relation_all_orders hp.one_lt w f _ hs hf
    · intro j hj; exact False.elim (odd_eigenvalue_ne_zero ho j hj)
    · simp only [freq] at hw
      simp only [eigenvalue_real]
      exact_mod_cast hw
  · intro i j he
    have hg:g i=g j := add_right_cancel he
    have hr (a:ZMod p) : representative a<p-2 := by
      have := representative_half ho a
      omega
    have hrep := congrArg ZMod.val hg
    change (representative i:ZMod (p-2)).val=(representative j:ZMod (p-2)).val at hrep
    rw [ZMod.val_natCast_of_lt (hr i),ZMod.val_natCast_of_lt (hr j)] at hrep
    exact (CyclePilotOddGapCount.lam_eq_iff _ _).mpr (representative_eq_reflect_pair i j hrep)
#print axioms complete_label
end WheelTwiceOddPrimeLabel
