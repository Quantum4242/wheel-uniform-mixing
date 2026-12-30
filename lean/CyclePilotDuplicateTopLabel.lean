import CyclePilotDuplicateTop
import CyclePilotFourfoldTopDigit

/-! Duplicate-top signed labels at the unchanged largest prime.
The sole extra equality identifies reflection orbits 1 and 2. -/
open scoped BigOperators
namespace CyclePilotDuplicateTop
open Finset CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine

def mag (r : ℕ) : ℕ := if r=0 then 1 else max 2 r
def ordinal (A : Finset ℕ) (r : ℕ) : ℤ :=
  if r=0 then 1 else if r-2∈A then -(mag r:ℤ) else mag r

theorem ord_abs (A : Finset ℕ) (r : ℕ) : |ordinal A r|=(mag r:ℤ) := by
  by_cases hr : r=0
  · simp [ordinal,mag,hr]
  · unfold ordinal
    rw [if_neg hr]
    split_ifs <;> simp

theorem ord_eq12 (A : Finset ℕ) : ordinal A 1=ordinal A 2 := by
  simp [ordinal,mag]

theorem mag_eq (a b : ℕ) :
    mag a=mag b ↔ a=b ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by
  unfold mag
  split_ifs <;> omega

def signedWeight (A : Finset ℕ) (i : ℕ) : ℤ :=
  if i∈A then -(weight i:ℤ) else weight i

theorem pair_ord (A : Finset ℕ) (h : ℕ) (hh : 2≤h) :
    ∑ i∈range h,ordinal A (i+1)=∑ i∈range (h-1),signedWeight A i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
  subst h
  rw [show 2+k=k+2 by omega,show k+2-1=k+1 by omega]
  rw [sum_range_succ',sum_range_succ',sum_range_succ']
  have hem : ∑ i∈range k,ordinal A (i+1+1+1)=
      ∑ i∈range k,signedWeight A (i+1) := by
    apply sum_congr rfl
    intro i hi
    have h1 : i+1+1+1-2=i+1 := by omega
    simp [ordinal,mag,signedWeight,weight,h1] <;> split_ifs <;> ring
  rw [hem]
  unfold ordinal signedWeight mag weight
  by_cases ha : 0∈A <;> simp [ha] <;> ring

theorem signed_total (A : Finset ℕ) (n : ℕ) (hA : A⊆range n) :
    ∑ i∈range n,signedWeight A i=(total n:ℤ)-2*(∑ i∈A,weight i:ℕ) := by
  classical
  have hv (i : ℕ) : signedWeight A i=(weight i:ℤ)-(if i∈A then 2*(weight i:ℤ) else 0) := by
    by_cases hi : i∈A <;> simp [signedWeight,hi] <;> ring
  simp_rw [hv]
  rw [sum_sub_distrib,← Nat.cast_sum]
  have ht : ∑ i∈range n, (if i∈A then 2*(weight i:ℤ) else 0) =
      2*∑ i∈A,(weight i:ℤ) := by
    rw [← sum_filter]
    have he : (range n).filter (·∈A)=A := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hA h,h⟩⟩
    rw [he,← mul_sum]
  rw [ht,← Nat.cast_sum]
  rfl

private theorem full_sum (h : ℕ) (A : Finset ℕ) :
    ∑ c : ZMod (2*h+1), ordinal A (representative c)=
      ordinal A 0+2*∑ j∈range h,ordinal A (j+1) := by
  classical
  calc
    _ = ∑ j : Fin (2*h+1), ordinal A (min j.val (2*h+1-j.val)) :=
      Fintype.sum_equiv (ZMod.finEquiv (2*h+1)).toEquiv.symm _ _ (by intro c; rfl)
    _ = ∑ j ∈ range (2*h+1), ordinal A (min j (2*h+1-j)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => ordinal A (min j (2*h+1-j))) (2*h+1)
    _ = _ := by
      rw [show 2*h+1=(h+1)+h by omega,sum_range_add]
      have he₁ : ∑ j ∈ range (h+1), ordinal A (min j ((h+1+h)-j)) =
          ∑ j ∈ range (h+1), ordinal A j := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_left (by omega)]
      have he₂ : ∑ j ∈ range h, ordinal A (min (h+1+j) ((h+1+h)-(h+1+j))) =
          ∑ j ∈ range h, ordinal A (h-j) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_right (by omega),show (h+1+h)-(h+1+j)=h-j by omega]
      rw [he₁,he₂,sum_range_succ']
      have href : ∑ j ∈ range h, ordinal A (h-j) =
          ∑ j ∈ range h, ordinal A (j+1) := by
        rw [← sum_range_reflect (fun j => ordinal A (j+1)) h]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show h-j=h-1-j+1 by omega]
      rw [href]
      ring

theorem top_exists (h : ℕ) [Fact (Nat.Prime (2*h+1))] (hh : 5≤h) :
    ∃ g : ZMod (2*h+1)→ZMod (2*h+1),
      (∑ x,g x)=0 ∧ g 0=1 ∧
      (∀ x y,g x=g y ↔
       representative x=representative y ∨
       (representative x=1 ∧ representative y=2) ∨
       (representative x=2 ∧ representative y=1)) ∧
      (∀ x y,g x≠ -g y) ∧
      (∀ x,g 0=(2:ℤ) • g x ∨ g 0=(-2:ℤ) • g x → representative x=h) := by
  obtain ⟨A,hA,hs⟩ := selected_sign_sum h hh
  let g : ZMod (2*h+1)→ZMod (2*h+1) := fun x=>ordinal A (representative x)
  have hb (x : ZMod (2*h+1)) : |ordinal A (representative x)|≤(h:ℤ) := by
    rw [ord_abs]
    have := representative_le h x
    unfold mag
    split_ifs <;> omega
  have castinj (x y : ZMod (2*h+1)) (e : g x=g y) :
      ordinal A (representative x)=ordinal A (representative y) := by
    have hd : ((2*h+1:ℕ):ℤ) ∣ ordinal A (representative x)-ordinal A (representative y) :=
      Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp e).symm
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd hd
    have := abs_sub (ordinal A (representative x)) (ordinal A (representative y))
    have := hb x
    have := hb y
    omega
  have h0 : g 0=1 := by simp [g,ordinal,representative]
  refine ⟨g,?_,h0,?_,?_,?_⟩
  · have ht := full_sum h A
    rw [pair_ord A h (by omega),signed_total A _ hA] at ht
    rw [show ordinal A 0=1 by simp [ordinal]] at ht
    have he := congrArg (fun z:ℤ=>(z:ZMod (2*h+1))) ht
    push_cast at he hs
    change (∑ x,(ordinal A (representative x):ZMod (2*h+1)))=0
    rw [he]
    linear_combination hs
  · intro x y
    constructor
    · intro he
      have hab := congrArg abs (castinj x y he)
      rw [ord_abs,ord_abs] at hab
      apply (mag_eq _ _).mp
      omega
    · intro he
      rcases he with h|h|h
      · simp [g,h]
      · simp [g,h.1,h.2,ord_eq12]
      · simp [g,h.1,h.2,ord_eq12]
  · intro x y he
    have he' : ((ordinal A (representative x):ℤ):ZMod (2*h+1))=
      ((-ordinal A (representative y):ℤ):ZMod (2*h+1)) := by simpa [g] using he
    have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he').symm
    have hlt : |ordinal A (representative x)- -ordinal A (representative y)|<
        ((2*h+1:ℕ):ℤ) := by
      calc
        _ ≤ |ordinal A (representative x)|+|-ordinal A (representative y)| := abs_sub _ _
        _ < _ := by rw [abs_neg]; have := hb x; have := hb y; omega
    have he0 := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hlt)
    have hrep := congrArg abs he0
    rw [abs_neg,ord_abs,ord_abs] at hrep
    have hm : mag (representative x)=mag (representative y) := by omega
    have hore : ordinal A (representative x)=ordinal A (representative y) := by
      rcases (mag_eq _ _).mp hm with h|h|h
      · rw [h]
      · rw [h.1,h.2,ord_eq12]
      · rw [h.1,h.2,ord_eq12]
    rw [hore] at he0
    have hab := ord_abs A (representative y)
    have hz : ordinal A (representative y)=0 := by omega
    rw [hz,abs_zero] at hab
    unfold mag at hab
    split_ifs at hab <;> omega
  · intro x he
    by_contra! hn
    have hx := representative_le h x
    have hm : |ordinal A (representative x)|<h := by
      rw [ord_abs]
      unfold mag
      split_ifs <;> omega
    rcases he with he|he
    · rw [h0,zsmul_eq_mul] at he
      have hcast : ((1:ℤ):ZMod (2*h+1))=
        ((2*ordinal A (representative x):ℤ):ZMod (2*h+1)) := by simpa [g] using he
      have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hcast).symm
      have hlt : |1-2*ordinal A (representative x)|<((2*h+1:ℕ):ℤ) := by
        calc
          _ ≤ |(1:ℤ)|+|2*ordinal A (representative x)| := abs_sub _ _
          _ < _ := by rw [abs_mul]; norm_num; omega
      have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
      omega
    · rw [h0,zsmul_eq_mul] at he
      have hcast : ((1:ℤ):ZMod (2*h+1))=
        ((-2*ordinal A (representative x):ℤ):ZMod (2*h+1)) := by simpa [g] using he
      have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hcast).symm
      have hlt : |1-(-2*ordinal A (representative x))|<((2*h+1:ℕ):ℤ) := by
        calc
          _ ≤ |(1:ℤ)|+|-2*ordinal A (representative x)| := abs_sub _ _
          _ < _ := by rw [abs_mul]; norm_num; omega
      have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
      omega

#print axioms top_exists
end CyclePilotDuplicateTop
