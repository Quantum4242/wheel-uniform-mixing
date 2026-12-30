import CyclePilotDuplicateTopMarker

/-! Canonical simultaneous swap of the two duplicated reflection
orbits. It exchanges ±1 with ±2 without changing the orientation. -/
noncomputable section
namespace CyclePilotDuplicateTop
open CyclePilotPrimePowerPhysical CyclePilotEightfoldNarrow

def sigma {h : ℕ} (x : ZMod (2*h+1)) : ZMod (2*h+1) :=
  if x=1 then 2 else if x=2 then 1 else if x= -1 then -2 else if x= -2 then -1 else x

private theorem distinct_four (h : ℕ) (hh : 5≤h) :
    (1:ZMod (2*h+1))≠2 ∧ (1:ZMod (2*h+1))≠ -1 ∧
    (1:ZMod (2*h+1))≠ -2 ∧ (2:ZMod (2*h+1))≠ -1 ∧
    (2:ZMod (2*h+1))≠ -2 ∧ (-1:ZMod (2*h+1))≠ -2 ∧
    (0:ZMod (2*h+1))≠1 ∧ (0:ZMod (2*h+1))≠2 ∧
    (0:ZMod (2*h+1))≠ -1 ∧ (0:ZMod (2*h+1))≠ -2 := by
  have hcast (a b : ℤ) (hab : a≠b) (ha : |a-b|<((2*h+1:ℕ):ℤ)) :
      (a:ZMod (2*h+1))≠(b:ZMod (2*h+1)) := by
    intro he
    have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he).symm
    exact hab (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ha))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using hcast (1) (2) (by decide) (by norm_num; omega)
  · simpa using hcast (1) (-1) (by decide) (by norm_num; omega)
  · simpa using hcast (1) (-2) (by decide) (by norm_num; omega)
  · simpa using hcast (2) (-1) (by decide) (by norm_num; omega)
  · simpa using hcast (2) (-2) (by decide) (by norm_num; omega)
  · simpa using hcast (-1) (-2) (by decide) (by norm_num; omega)
  · simpa using hcast (0) (1) (by decide) (by norm_num; omega)
  · simpa using hcast (0) (2) (by decide) (by norm_num; omega)
  · simpa using hcast (0) (-1) (by decide) (by norm_num; omega)
  · simpa using hcast (0) (-2) (by decide) (by norm_num; omega)

theorem sigma_one (h : ℕ) : sigma (1:ZMod (2*h+1))=2 := by simp [sigma]
theorem sigma_two (h : ℕ) (hh : 5≤h) : sigma (2:ZMod (2*h+1))=1 := by
  have H := distinct_four h hh
  simp [sigma,Ne.symm H.1]
theorem sigma_neg_one (h : ℕ) (hh : 5≤h) : sigma (-1:ZMod (2*h+1))= -2 := by
  have H := distinct_four h hh
  simp [sigma,Ne.symm H.2.1,Ne.symm H.2.2.2.1]
theorem sigma_neg_two (h : ℕ) (hh : 5≤h) : sigma (-2:ZMod (2*h+1))= -1 := by
  have H := distinct_four h hh
  simp [sigma,Ne.symm H.2.2.1,Ne.symm H.2.2.2.2.1,Ne.symm H.2.2.2.2.2.1]
theorem sigma_zero (h : ℕ) (hh : 5≤h) : sigma (0:ZMod (2*h+1))=0 := by
  have H := distinct_four h hh
  simp [sigma,H.2.2.2.2.2.2.1,H.2.2.2.2.2.2.2.1,H.2.2.2.2.2.2.2.2.1,H.2.2.2.2.2.2.2.2.2]

theorem sigma_fixed_else {h : ℕ} (x : ZMod (2*h+1))
    (h1 : x≠1) (h2 : x≠2) (h3 : x≠ -1) (h4 : x≠ -2) : sigma x=x := by
  simp [sigma,h1,h2,h3,h4]

theorem sigma_inv (h : ℕ) (hh : 5≤h) : Function.Involutive (sigma (h:=h)) := by
  intro x
  by_cases h1 : x=1
  · simp [h1,sigma_one,sigma_two h hh]
  by_cases h2 : x=2
  · simp [h2,sigma_one,sigma_two h hh]
  by_cases h3 : x= -1
  · simp [h3,sigma_neg_one h hh,sigma_neg_two h hh]
  by_cases h4 : x= -2
  · simp [h4,sigma_neg_one h hh,sigma_neg_two h hh]
  rw [sigma_fixed_else x h1 h2 h3 h4,sigma_fixed_else x h1 h2 h3 h4]

theorem sigma_reflect (h : ℕ) (hh : 5≤h) (x : ZMod (2*h+1)) : sigma (-x)= -sigma x := by
  by_cases h1 : x=1
  · simp [h1,sigma_one,sigma_neg_one h hh]
  by_cases h2 : x=2
  · simp [h2,sigma_two h hh,sigma_neg_two h hh]
  by_cases h3 : x= -1
  · simp [h3,sigma_one,sigma_neg_one h hh]
  by_cases h4 : x= -2
  · simp [h4,sigma_two h hh,sigma_neg_two h hh]
  have hn1 : -x≠1 := fun he=>h3 (neg_eq_iff_eq_neg.mp he)
  have hn2 : -x≠2 := fun he=>h4 (neg_eq_iff_eq_neg.mp he)
  have hn3 : -x≠ -1 := fun he=>h1 (neg_injective he)
  have hn4 : -x≠ -2 := fun he=>h2 (neg_injective he)
  rw [sigma_fixed_else (-x) hn1 hn2 hn3 hn4,sigma_fixed_else x h1 h2 h3 h4]

theorem representative_sigma (h : ℕ) (hh : 5≤h) (x : ZMod (2*h+1)) :
    representative (sigma x)=
      if representative x=1 then 2 else if representative x=2 then 1 else representative x := by
  have hr1 : representative (1:ZMod (2*h+1))=1 := rep_small 1 (by omega)
  have hr2 : representative (2:ZMod (2*h+1))=2 := rep_small 2 (by omega)
  by_cases h1 : x=1
  · simp [h1,sigma_one,hr1,hr2]
  by_cases h2 : x=2
  · simp [h2,sigma_two h hh,hr1,hr2]
  by_cases h3 : x= -1
  · simp [h3,sigma_neg_one h hh,rep_neg,hr1,hr2]
  by_cases h4 : x= -2
  · simp [h4,sigma_neg_two h hh,rep_neg,hr1,hr2]
  have hn1 : representative x≠1 := by
    intro he
    rcases representative_eq_reflect_pair x 1 (he.trans hr1.symm) with h|h
    · exact h1 h
    · exact h3 h
  have hn2 : representative x≠2 := by
    intro he
    rcases representative_eq_reflect_pair x 2 (he.trans hr2.symm) with h|h
    · exact h2 h
    · exact h4 h
  simp [sigma_fixed_else x h1 h2 h3 h4,hn1,hn2]

theorem coarse_top (h : ℕ) [Fact (Nat.Prime (2*h+1))] (hh : 5≤h) :
    ∃ g : ZMod (2*h+1)→ZMod (2*h+1),
      (∑ x,g x)=0 ∧ g 0=1 ∧
      (∀ x y,g x=g y ↔ x=y ∨ x= -y ∨ x=sigma y ∨ x= -sigma y) ∧
      (∀ x y,g x≠ -g y) ∧
      (∀ x,g 0=(2:ℤ) • g x ∨ g 0=(-2:ℤ) • g x → representative x=h) := by
  obtain ⟨g,hgs,hg0,hge,hgn,hga⟩ := top_exists h hh
  refine ⟨g,hgs,hg0,?_,hgn,hga⟩
  intro x y
  constructor
  · intro he
    rcases (hge x y).mp he with H|H|H
    · exact (representative_eq_reflect_pair _ _ H).imp id Or.inl
    · have he : representative x=representative (sigma y) := by rw [representative_sigma h hh,H.2]; simpa using H.1
      exact Or.inr (Or.inr (representative_eq_reflect_pair _ _ he))
    · have he : representative x=representative (sigma y) := by rw [representative_sigma h hh,H.2]; simpa using H.1
      exact Or.inr (Or.inr (representative_eq_reflect_pair _ _ he))
  · rintro (rfl|rfl|rfl|rfl)
    · rfl
    · exact (hge _ _).mpr (Or.inl (rep_neg _))
    · apply (hge _ _).mpr
      rw [representative_sigma h hh]
      split_ifs with H1 H2
      · exact Or.inr (Or.inr ⟨rfl,H1⟩)
      · exact Or.inr (Or.inl ⟨rfl,H2⟩)
      · exact Or.inl rfl
    · apply (hge _ _).mpr
      rw [rep_neg,representative_sigma h hh]
      split_ifs with H1 H2
      · exact Or.inr (Or.inr ⟨rfl,H1⟩)
      · exact Or.inr (Or.inl ⟨rfl,H2⟩)
      · exact Or.inl rfl

#print axioms sigma_inv
#print axioms sigma_reflect
#print axioms coarse_top
end CyclePilotDuplicateTop
