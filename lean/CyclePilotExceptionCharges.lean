import CyclePilotOddChargeSeparation

/-! Structural exceptional charge analysis. Supports isolate all
multi-exception central terms; at singleton support the only ordinary
difference collision is the third-root eigenvalue -1. -/
noncomputable section
namespace CyclePilotExceptionCharges
open scoped BigOperators
open CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotOddChargeSeparation CyclePilotTwiceOddHaar
variable {m : ℕ} [NeZero m] [NeZero (2*m)] {K : Type*} [DecidableEq K]

def ordinary (k : K) (i : ZMod m) : K→ℂ := fun l=>if l=k then χ i else 0
def center (i : ZMod m) : K→ℂ := fun _=>-(lam i:ℂ)

theorem ordinary_ne_zero (k : K) (i : ZMod m) : ordinary k i≠0 := by
  intro h
  have he := congrFun h k
  exact root_ne_zero i (by simpa [ordinary] using he)

theorem center_ne_zero [Nonempty K] (hm : Odd m) (i : ZMod m) :
    (center i : K→ℂ)≠0 := by
  intro h
  obtain ⟨k⟩ := ‹Nonempty K›
  have he := congrFun h k
  have hz : lam i=0 := by exact_mod_cast (neg_eq_zero.mp (by simpa [center] using he))
  exact odd_lam_add_ne_zero hm i i (by rw [hz,zero_add])

theorem ordinary_eq (k l : K) (i j : ZMod m) :
    ordinary k i=ordinary l j ↔ k=l ∧ i=j := by
  constructor
  · intro h
    have he := congrFun h k
    have hk : k=l := by
      by_contra hn
      exact root_ne_zero i (by simpa [ordinary,hn] using he)
    subst l
    exact ⟨rfl,ZMod.injective_stdAddChar (by simpa [ordinary] using he)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem center_eq [Nonempty K] (i j : ZMod m) :
    (center i : K→ℂ)=center j ↔ i=j ∨ i= -j := by
  constructor
  · intro h
    obtain ⟨k⟩ := ‹Nonempty K›
    have he := congrFun h k
    have hl : lam i=lam j := by exact_mod_cast (neg_inj.mp (by simpa [center] using he))
    exact (lam_eq_iff _ _).mp hl
  · intro h
    have he := (lam_eq_iff _ _).mpr h
    funext k; unfold center; rw [he]

theorem ordinary_eq_center (hm : Odd m) (k : K) (i j : ZMod m)
    (h : ordinary k i=center j) :
    (∀ l : K,l=k) ∧ i=0 ∧ 3∣m ∧
      (j=((m/3:ℕ):ZMod m) ∨ j= -((m/3:ℕ):ZMod m)) := by
  have he := congrFun h k
  have hx := exceptional_charge hm i j (by simpa [ordinary,center] using he)
  refine ⟨?_,hx⟩
  intro l
  by_contra hl
  have h' := congrFun h l
  have hz : (0:ℂ)=-(lam j:ℂ) := by simpa [ordinary,center,hl] using h'
  have hz' : lam j=0 := by exact_mod_cast (neg_eq_zero.mp hz.symm)
  exact odd_lam_add_ne_zero hm j j (by rw [hz',zero_add])

theorem ordinary_sum_ne_zero (hm : Odd m) (k l : K) (i j : ZMod m) :
    ordinary k i+ordinary l j≠0 := by
  intro h
  have he := congrFun h k
  by_cases hk:k=l
  · subst l
    exact root_add_ne_zero hm i j (by simpa [ordinary] using he)
  · exact root_ne_zero i (by simpa [ordinary,hk] using he)

theorem center_sum_ne_zero [Nonempty K] (hm : Odd m) (i j : ZMod m) :
    (center i : K→ℂ)+center j≠0 := by
  intro h
  obtain ⟨k⟩ := ‹Nonempty K›
  have he := congrFun h k
  have hz : -(lam i:ℂ)-(lam j:ℂ)=0 := by simpa [center,sub_eq_add_neg] using he
  have hz' : (lam i:ℂ)+(lam j:ℂ)=0 := by linear_combination -hz
  exact odd_lam_add_ne_zero hm i j (by exact_mod_cast hz')

theorem ordinary_center_sum_ne_zero (hm : Odd m) (k : K) (i j : ZMod m) :
    ordinary k i+center j≠0 := by
  intro h
  have he := congrFun h k
  have hz : χ i-(lam j:ℂ)=0 := by simpa [ordinary,center,sub_eq_add_neg] using he
  exact opposite_charge_impossible hm i j (sub_eq_zero.mp hz)

#print axioms ordinary_eq
#print axioms center_eq
#print axioms ordinary_eq_center
#print axioms ordinary_sum_ne_zero
#print axioms center_sum_ne_zero
#print axioms ordinary_center_sum_ne_zero
end CyclePilotExceptionCharges
