import CyclePilotCorrelatedCycle
import CyclePilotPrimePowerPhysical

/-! Explicit signed-injective cosine labels for every odd prime >= 7.
The enlarged modulus is p+2 or p+8, and the complete root fibre sums
vanish already over the integers. -/
noncomputable section
namespace CyclePilotFourfoldCosine
open scoped BigOperators
open Finset CyclePilotPrimePowerPhysical

def alt (r : ℕ) : ℤ := if r%2=0 then -(r:ℤ) else r

def topSize (h : ℕ) : ℕ := if h%2=0 then 2*h+9 else 2*h+3

def ordinal (h r : ℕ) : ℤ :=
  if r=0 then (if h%2=0 then (h:ℤ)+4 else -((h:ℤ)+1))
  else if h%2=0 ∧ r=1 then -1 else alt r

def cosineLabel {h : ℕ} (c : ZMod (2*h+1)) : ZMod (topSize h) :=
  (ordinal h (representative c) : ℤ)

theorem alt_sum (h : ℕ) :
    ∑ r ∈ Finset.range h, alt (r+1) =
      if h%2=0 then -((h/2:ℕ):ℤ) else (((h+1)/2:ℕ):ℤ) := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Finset.sum_range_succ,ih]
      unfold alt
      split_ifs <;> omega

theorem ordinal_sum (h : ℕ) (hh : 0<h) :
    ordinal h 0 + 2*∑ r ∈ Finset.range h, ordinal h (r+1)=0 := by
  by_cases he : h%2=0
  · have ht (r : ℕ) : ordinal h (r+1)=alt (r+1)-(if r=0 then 2 else 0) := by
      by_cases hr : r=0
      · simp [hr,ordinal,he,alt]
      · have hne : r+1≠1 := by omega
        simp [ordinal,he,hr,hne]
    simp_rw [ht,sum_sub_distrib]
    rw [alt_sum,if_pos he]
    simp [ordinal,he,hh]
    omega
  · have ht (r : ℕ) : ordinal h (r+1)=alt (r+1) := by simp [ordinal,he]
    simp_rw [ht]
    rw [alt_sum,if_neg he]
    simp [ordinal,he]
    omega

theorem ordinal_abs (h r : ℕ) : |ordinal h r| =
    if r=0 then (if h%2=0 then (h:ℤ)+4 else (h:ℤ)+1) else r := by
  unfold ordinal alt
  split_ifs <;> simp [abs_of_nonneg,abs_of_nonpos] <;> omega

theorem ordinal_abs_injective (h : ℕ) {r s : ℕ} (hr : r≤h) (hs : s≤h)
    (he : |ordinal h r|=|ordinal h s|) : r=s := by
  simp only [ordinal_abs] at he
  split_ifs at he <;> omega

theorem ordinal_ne_zero (h r : ℕ) : ordinal h r≠0 := by
  intro he
  have hh := ordinal_abs h r
  rw [he,abs_zero] at hh
  split_ifs at hh <;> omega

theorem ordinal_bound (h r : ℕ) (hr : r≤h) :
    2*|ordinal h r| < (topSize h:ℤ) := by
  rw [ordinal_abs]
  unfold topSize
  split_ifs <;> omega

theorem topSize_bound (h : ℕ) (hh : 3≤h) (he : h%2=0 → 6≤h) :
    2≤topSize h ∧ topSize h<2*(2*h+1)-1 := by
  unfold topSize
  split_ifs <;> omega

theorem signed_ordinal_eq (h : ℕ) {r t : ℕ} (hr : r≤h) (ht : t≤h)
    (a b : ℤ) (ha : a=1 ∨ a=-1) (hb : b=1 ∨ b=-1)
    (he : ((a*ordinal h r : ℤ):ZMod (topSize h)) =
      ((b*ordinal h t : ℤ):ZMod (topSize h))) : r=t ∧ a=b := by
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp he
  have hd : (topSize h:ℤ) ∣ a*ordinal h r-b*ordinal h t := Int.modEq_iff_dvd.mp hmod.symm
  have h₁ := ordinal_bound h r hr
  have h₂ := ordinal_bound h t ht
  have ha' : |a|=1 := by rcases ha with rfl|rfl <;> norm_num
  have hb' : |b|=1 := by rcases hb with rfl|rfl <;> norm_num
  have hdiff : |a*ordinal h r-b*ordinal h t| < (topSize h:ℤ) := by
    calc
      _ ≤ |a*ordinal h r|+|b*ordinal h t| := abs_sub _ _
      _ = |ordinal h r|+|ordinal h t| := by rw [abs_mul,abs_mul,ha',hb',one_mul,one_mul]
      _ < _ := by omega
  have hEq : a*ordinal h r=b*ordinal h t :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hdiff)
  have hh : |ordinal h r|=|ordinal h t| := by
    have hh := congrArg abs hEq
    simpa [abs_mul,ha',hb'] using hh
  have hrt := ordinal_abs_injective h hr ht hh
  refine ⟨hrt,?_⟩
  subst t
  exact mul_right_cancel₀ (ordinal_ne_zero h r) hEq

theorem signed_ordinal_nonzero (h r : ℕ) (hr : r≤h) (a : ℤ)
    (ha : a=1 ∨ a=-1) :
    ((a*ordinal h r : ℤ):ZMod (topSize h))≠0 := by
  intro he
  have he' : ((a*ordinal h r:ℤ):ZMod (topSize h))=((0:ℤ):ZMod (topSize h)) := by simpa using he
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp he'
  have hd : (topSize h:ℤ) ∣ a*ordinal h r := by simpa using Int.modEq_iff_dvd.mp hm.symm
  have h₁ := ordinal_bound h r hr
  have ha' : |a|=1 := by rcases ha with rfl|rfl <;> norm_num
  have hlt : |a*ordinal h r|<(topSize h:ℤ) := by
    rw [abs_mul,ha',one_mul]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact ordinal_ne_zero h r ((mul_eq_zero.mp hz).resolve_left (by rcases ha with rfl|rfl <;> norm_num))

theorem representative_le (h : ℕ) (c : ZMod (2*h+1)) : representative c≤h := by
  have hc := ZMod.val_lt c
  unfold representative
  by_cases hh : c.val≤2*h+1-c.val
  · rw [min_eq_left hh]; omega
  · rw [min_eq_right (by omega)]; omega

theorem cosineLabel_reflect (h : ℕ) (c : ZMod (2*h+1)) :
    cosineLabel (-c)=cosineLabel c := by
  have hc := ZMod.val_lt c
  unfold cosineLabel representative
  rw [val_neg_reflect]
  unfold CyclePilotReduction.reflectExponent
  by_cases hz : c.val=0
  · simp [hz]
  · rw [if_neg hz,show 2*h+1-(2*h+1-c.val)=c.val by omega,min_comm]

theorem cosineLabel_sum (h : ℕ) (hh : 0<h) :
    ∑ c : ZMod (2*h+1), cosineLabel c=0 := by
  classical
  have hs : ∑ c : ZMod (2*h+1), ordinal h (representative c)=0 := by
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
  have hc := congrArg (fun z : ℤ => (z:ZMod (topSize h))) hs
  simpa [cosineLabel,Int.cast_sum] using hc

#print axioms ordinal_sum
#print axioms topSize_bound
#print axioms signed_ordinal_eq
#print axioms signed_ordinal_nonzero
#print axioms cosineLabel_reflect
#print axioms cosineLabel_sum
end CyclePilotFourfoldCosine
