import CyclePilotFourfoldCosine

/-! Signed top-digit cosine labels for all odd prime bases, including the
small ternary and quinary bases used only after a nontrivial residue lift. -/
noncomputable section
namespace CyclePilotFourfoldTopDigit
open scoped BigOperators
open Finset CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine

def modulus (h : ℕ) : ℕ := if h=2 then 9 else topSize h

def topOrdinal (h r : ℕ) : ℤ :=
    if h=2 then (if r=0 then 4 else if r=1 then 1 else -3) else ordinal h r

def topLabel {h : ℕ} (c : ZMod (2*h+1)) : ZMod (modulus h) :=
    (topOrdinal h (representative c) : ℤ)

theorem modulus_bound (h : ℕ) (hp : Nat.Prime (2*h+1)) :
    2≤modulus h ∧ modulus h≤2*(2*h+1)-1 := by
  have hh : 0<h := by have := hp.two_le; omega
  by_cases h2 : h=2
  · subst h; decide
  · by_cases h1 : h=1
    · subst h; decide
    · have h3 : 3≤h := by omega
      have h6 : h%2=0 → 6≤h := by
        intro he
        by_contra! hlt
        have h4 : h=4 := by omega
        rw [h4] at hp
        exact (by decide : ¬Nat.Prime 9) hp
      have hh := topSize_bound h h3 h6
      simpa [modulus,h2] using ⟨hh.1,hh.2.le⟩

theorem top_abs_injective (h r s : ℕ) (hr : r≤h) (hs : s≤h)
    (he : |topOrdinal h r|=|topOrdinal h s|) : r=s := by
  by_cases h2 : h=2
  · subst h
    interval_cases r <;> interval_cases s <;> norm_num [topOrdinal] at he <;> omega
  · exact ordinal_abs_injective h hr hs (by simpa [topOrdinal,h2] using he)

theorem top_nonzero (h r : ℕ) (hr : r≤h) : topOrdinal h r≠0 := by
  by_cases h2 : h=2
  · subst h
    interval_cases r <;> norm_num [topOrdinal]
  · simpa [topOrdinal,h2] using ordinal_ne_zero h r

theorem top_bound (h r : ℕ) (hr : r≤h) :
    2*|topOrdinal h r| < (modulus h:ℤ) := by
  by_cases h2 : h=2
  · subst h
    interval_cases r <;> norm_num [topOrdinal,modulus]
  · simpa [topOrdinal,modulus,h2] using ordinal_bound h r hr

theorem top_signed_eq (h : ℕ) {r t : ℕ} (hr : r≤h) (ht : t≤h)
    (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (he : ((a*topOrdinal h r:ℤ):ZMod (modulus h)) =
      ((b*topOrdinal h t:ℤ):ZMod (modulus h))) : r=t ∧ a=b := by
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp he
  have hd : (modulus h:ℤ) ∣ a*topOrdinal h r-b*topOrdinal h t := Int.modEq_iff_dvd.mp hmod.symm
  have h₁ := top_bound h r hr
  have h₂ := top_bound h t ht
  have ha' : |a|=1 := by rcases ha with rfl|rfl <;> norm_num
  have hb' : |b|=1 := by rcases hb with rfl|rfl <;> norm_num
  have hdiff : |a*topOrdinal h r-b*topOrdinal h t| < (modulus h:ℤ) := by
    calc
      _ ≤ |a*topOrdinal h r|+|b*topOrdinal h t| := abs_sub _ _
      _ = |topOrdinal h r|+|topOrdinal h t| := by rw [abs_mul,abs_mul,ha',hb',one_mul,one_mul]
      _ < _ := by omega
  have hEq : a*topOrdinal h r=b*topOrdinal h t :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hdiff)
  have hh : |topOrdinal h r|=|topOrdinal h t| := by
    have hh := congrArg abs hEq
    simpa [abs_mul,ha',hb'] using hh
  have hrt := top_abs_injective h r t hr ht hh
  refine ⟨hrt,?_⟩
  subst t
  exact mul_right_cancel₀ (top_nonzero h r hr) hEq

theorem top_signed_nonzero (h r : ℕ) (hr : r≤h) (a : ℤ) (ha : a=1 ∨ a=-1) :
    ((a*topOrdinal h r:ℤ):ZMod (modulus h))≠0 := by
  intro he
  have he' : ((a*topOrdinal h r:ℤ):ZMod (modulus h))=((0:ℤ):ZMod (modulus h)) := by simpa using he
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp he'
  have hd : (modulus h:ℤ) ∣ a*topOrdinal h r := by simpa using Int.modEq_iff_dvd.mp hm.symm
  have h₁ := top_bound h r hr
  have ha' : |a|=1 := by rcases ha with rfl|rfl <;> norm_num
  have hlt : |a*topOrdinal h r|<(modulus h:ℤ) := by
    rw [abs_mul,ha',one_mul]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact top_nonzero h r hr ((mul_eq_zero.mp hz).resolve_left (by rcases ha with rfl|rfl <;> norm_num))

theorem topLabel_reflect (h : ℕ) (c : ZMod (2*h+1)) :
    topLabel (-c)=topLabel c := by
  have hc := ZMod.val_lt c
  unfold topLabel representative
  rw [val_neg_reflect]
  unfold CyclePilotReduction.reflectExponent
  by_cases hz : c.val=0
  · simp [hz]
  · rw [if_neg hz,show 2*h+1-(2*h+1-c.val)=c.val by omega,min_comm]

theorem ordinalFullSum (h : ℕ) (hh : 0<h) : ∑ c : ZMod (2*h+1), ordinal h (representative c)=0 := by
  classical
  calc
    _ = ∑ j : Fin (2*h+1), ordinal h (min j.val (2*h+1-j.val)) :=
      Fintype.sum_equiv (ZMod.finEquiv (2*h+1)).toEquiv.symm _ _ (by intro c; rfl)
    _ = ∑ j ∈ Finset.range (2*h+1), ordinal h (min j (2*h+1-j)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => ordinal h (min j (2*h+1-j))) (2*h+1)
    _ = 0 := by
      rw [show 2*h+1=(h+1)+h by omega,Finset.sum_range_add]
      have he₁ : ∑ j ∈ Finset.range (h+1), ordinal h (min j ((h+1+h)-j)) =
          ∑ j ∈ Finset.range (h+1), ordinal h j := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_left (by omega)]
      have he₂ : ∑ j ∈ Finset.range h, ordinal h (min (h+1+j) ((h+1+h)-(h+1+j))) =
          ∑ j ∈ Finset.range h, ordinal h (h-j) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_right (by omega),show (h+1+h)-(h+1+j)=h-j by omega]
      rw [he₁,he₂,Finset.sum_range_succ']
      have href : ∑ j ∈ Finset.range h, ordinal h (h-j) =
          ∑ j ∈ Finset.range h, ordinal h (j+1) := by
        rw [← Finset.sum_range_reflect (fun j => ordinal h (j+1)) h]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show h-j=h-1-j+1 by omega]
      rw [href]
      have := ordinal_sum h hh
      linarith

theorem topLabel_sum (h : ℕ) (hh : 0<h) :
    ∑ c : ZMod (2*h+1),topLabel c=0 := by
  by_cases h2 : h=2
  · subst h
    decide
  · have hs : ∑ c : ZMod (2*h+1),topOrdinal h (representative c)=0 := by
      simpa [topOrdinal,h2] using ordinalFullSum h hh
    have hc := congrArg (fun z : ℤ => (z:ZMod (modulus h))) hs
    simpa [topLabel,Int.cast_sum] using hc

#print axioms modulus_bound
#print axioms top_abs_injective
#print axioms top_signed_eq
#print axioms top_signed_nonzero
#print axioms topLabel_reflect
#print axioms topLabel_sum
end CyclePilotFourfoldTopDigit
