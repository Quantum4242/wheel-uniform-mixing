import CyclePilotFourfoldTopDigit
import CyclePilotStrongBertrand
import CyclePilotTernaryTupleSame

/-! Signed top labels with the omitted ±1/2 orbit. A single
interval subset-sum lemma replaces ad hoc sign searches. -/
noncomputable section
namespace CyclePilotSignedTop
open Finset CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine

def total (h : ℕ) : ℕ := ∑ i∈range h, (i+2)

theorem total_succ (h : ℕ) : total (h+1)=total h+(h+2) := by
  simp [total,sum_range_succ]

theorem total_bound (h : ℕ) (hh : 3≤h) : 2*h+3≤total h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [total_succ]
    by_cases h3 : 3≤h
    · have := ih h3
      omega
    · have he : h=2 := by omega
      subst h
      decide

theorem total_bound_strict (h : ℕ) (hh : 4≤h) : 2*h+4≤total h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  rw [total_succ]
  have := total_bound k (by omega)
  omega

/-- Subset sums of 2,3,…,h+1 contain the whole interior interval. -/
theorem subset_sum (h : ℕ) (hh : 3≤h) (u : ℕ) (hu : 2≤u)
    (hu' : u≤total h-2) :
    ∃ A : Finset ℕ, A⊆range h ∧ ∑ i∈A,(i+2)=u := by
  induction h generalizing u with
  | zero => omega
  | succ h ih =>
    by_cases h3 : 3≤h
    · have hT := total_bound h h3
      by_cases hl : u≤total h-2
      · obtain ⟨A,hA,hs⟩ := ih h3 u hu hl
        exact ⟨A,hA.trans (range_mono (by omega)),hs⟩
      · have huv : 2≤u-(h+2) := by omega
        have hu'' : u-(h+2)≤total h-2 := by rw [total_succ] at hu'; omega
        obtain ⟨A,hA,hs⟩ := ih h3 (u-(h+2)) huv hu''
        have hnot : h∉A := fun hn=>not_lt_of_ge le_rfl (mem_range.mp (hA hn))
        refine ⟨insert h A,?_,?_⟩
        · intro a ha
          rcases mem_insert.mp ha with rfl|ha
          · simp
          · exact range_mono (by omega : h≤h+1) (hA ha)
        · rw [sum_insert hnot,hs]
          omega
    · have he : h=2 := by omega
      subst h
      change u≤7 at hu'
      interval_cases u
      · exact ⟨{0},by decide,by decide⟩
      · exact ⟨{1},by decide,by decide⟩
      · exact ⟨{2},by decide,by decide⟩
      · exact ⟨{0,1},by decide,by decide⟩
      · exact ⟨{0,2},by decide,by decide⟩
      · exact ⟨{1,2},by decide,by decide⟩

def ordinal (A : Finset ℕ) (r : ℕ) : ℤ :=
  if r=0 then 1 else if r-1∈A then -((r+1:ℕ):ℤ) else (r+1:ℕ)

theorem ord_abs (A : Finset ℕ) (r : ℕ) :
    |ordinal A r| = (r:ℤ)+1 := by
  unfold ordinal
  split_ifs <;> simp [abs_of_nonneg,abs_of_nonpos] <;> omega

theorem ord_total (h : ℕ) (A : Finset ℕ) (hA : A⊆range h) :
    ordinal A 0+2*∑ i∈range h,ordinal A (i+1)=
      1+2*((total h:ℤ)-2*(∑ i∈A,(i+2:ℕ):ℤ)) := by
  classical
  have hv (i : ℕ) : ordinal A (i+1)=((i+2:ℕ):ℤ)-(if i∈A then 2*((i+2:ℕ):ℤ) else 0) := by
    by_cases hi : i∈A <;> simp [ordinal,hi] <;> ring
  simp_rw [hv]
  rw [sum_sub_distrib,← Nat.cast_sum]
  have ht : ∑ i∈range h, (if i∈A then 2*((i+2:ℕ):ℤ) else 0) =
      2*∑ i∈A,((i+2:ℕ):ℤ) := by
    rw [← sum_filter]
    have he : (range h).filter (·∈A)=A := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hA h,h⟩⟩
    rw [he,← mul_sum]
  rw [ht]
  simp [ordinal,total]

private theorem select (h m : ℕ) (hh : 3≤h) (hmlo : 2*h+3<m)
    (hmhi : m<4*h+2) (hodd : Odd m) (hsmall : h=3 → m=11) :
    ∃ A : Finset ℕ,A⊆range h ∧
      (ordinal A 0+2*∑ i∈range h,ordinal A (i+1)=(m:ℤ) ∨
       ordinal A 0+2*∑ i∈range h,ordinal A (i+1)=-(m:ℤ)) := by
  by_cases h3 : h=3
  · subst h
    have hm : m=11 := hsmall rfl
    subst m
    exact ⟨{0},by decide,Or.inl (by decide)⟩
  have hh4 : 4≤h := by omega
  have hT := total_bound_strict h hh4
  obtain ⟨a,ha⟩ := hodd
  by_cases he : (total h-a)%2=0
  · let u := (total h-a)/2
    have h1 : 2≤u := by dsimp [u]; omega
    have h2 : u≤total h-2 := by dsimp [u]; omega
    obtain ⟨A,hA,hs⟩ := subset_sum h hh u h1 h2
    refine ⟨A,hA,Or.inl ?_⟩
    rw [ord_total _ _ hA,← Nat.cast_sum,hs]
    dsimp [u]
    omega
  · let u := (total h+a+1)/2
    have h1 : 2≤u := by dsimp [u]; omega
    have h2 : u≤total h-2 := by dsimp [u]; omega
    obtain ⟨A,hA,hs⟩ := subset_sum h hh u h1 h2
    refine ⟨A,hA,Or.inr ?_⟩
    rw [ord_total _ _ hA,← Nat.cast_sum,hs]
    dsimp [u]
    omega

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

theorem top_exists (h m : ℕ) [NeZero m] (hh : 3≤h)
    (hmlo : 2*h+3<m) (hmhi : m<4*h+2) (hodd : Odd m) (hsmall : h=3 → m=11) :
    ∃ g : ZMod (2*h+1)→ZMod m,
      (∑ x,g x)=0 ∧ (∀ x y,g x=g y ↔ x=y ∨ x= -y) ∧
      (∀ x y,g x≠ -g y) ∧
      (∀ x,g 0 ≠ (-2:ℤ) • g x ∧ g 0 ≠ (2:ℤ) • g x) := by
  obtain ⟨A,hA,hs⟩ := select h m hh hmlo hmhi hodd hsmall
  let g : ZMod (2*h+1)→ZMod m := fun x=>ordinal A (representative x)
  have hb (x : ZMod (2*h+1)) : |ordinal A (representative x)|≤(h:ℤ)+1 := by
    rw [ord_abs]
    have := representative_le h x
    omega
  have castinj (x y : ZMod (2*h+1)) (e : g x=g y) :
      ordinal A (representative x)=ordinal A (representative y) := by
    have hd : (m:ℤ) ∣ ordinal A (representative x)-ordinal A (representative y) :=
      Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp e).symm
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd hd
    have := abs_sub (ordinal A (representative x)) (ordinal A (representative y))
    have := hb x
    have := hb y
    omega
  refine ⟨g,?_,?_,?_,?_⟩
  · have hs' := full_sum h A
    rcases hs with hs|hs
    · rw [hs] at hs'
      have he := congrArg (fun z : ℤ=>(z:ZMod m)) hs'
      simpa [g,Int.cast_sum] using he
    · rw [hs] at hs'
      have he := congrArg (fun z : ℤ=>(z:ZMod m)) hs'
      simpa [g,Int.cast_sum] using he
  · intro x y
    constructor
    · intro he
      have hab := congrArg abs (castinj x y he)
      rw [ord_abs,ord_abs] at hab
      exact representative_eq_reflect_pair x y (by omega)
    · intro he
      rcases he with rfl|he
      · rfl
      · rw [he]
        have hv := ZMod.val_lt y
        unfold g representative
        rw [val_neg_reflect]
        unfold CyclePilotReduction.reflectExponent
        by_cases hz : y.val=0
        · simp [hz]
        · rw [if_neg hz,show 2*h+1-(2*h+1-y.val)=y.val by omega,min_comm]
  · intro x y he
    have he' : ((ordinal A (representative x):ℤ):ZMod m)=((-ordinal A (representative y):ℤ):ZMod m) := by simpa [g] using he
    have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he').symm
    have hb' : |ordinal A (representative x)- -ordinal A (representative y)|<(m:ℤ) := by
      calc
        _ ≤ |ordinal A (representative x)|+|-ordinal A (representative y)| := abs_sub _ _
        _ < _ := by rw [abs_neg]; have := hb x; have := hb y; omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hd hb'
    have he0 := sub_eq_zero.mp h0
    have hrep := congrArg abs he0
    rw [abs_neg,ord_abs,ord_abs] at hrep
    have hre : representative x=representative y := by omega
    rw [hre] at he0
    have hab := ord_abs A (representative y)
    have hz : ordinal A (representative y)=0 := by omega
    rw [hz,abs_zero] at hab
    omega
  · intro x
    have h0 : g 0=(1:ZMod m) := by simp [g,ordinal,representative]
    constructor <;> intro he
    · rw [h0,zsmul_eq_mul] at he
      have hcast : ((1:ℤ):ZMod m)=((-2*ordinal A (representative x):ℤ):ZMod m) := by simpa [g] using he
      have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hcast).symm
      have hlt : |1-(-2*ordinal A (representative x))|<(m:ℤ) := by
        calc
          _ ≤ |(1:ℤ)|+|-2*ordinal A (representative x)| := abs_sub _ _
          _ < _ := by rw [abs_mul]; norm_num; have := hb x; omega
      have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
      omega
    · rw [h0,zsmul_eq_mul] at he
      have hcast : ((1:ℤ):ZMod m)=((2*ordinal A (representative x):ℤ):ZMod m) := by simpa [g] using he
      have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp hcast).symm
      have hlt : |1-(2*ordinal A (representative x))|<(m:ℤ) := by
        calc
          _ ≤ |(1:ℤ)|+|2*ordinal A (representative x)| := abs_sub _ _
          _ < _ := by rw [abs_mul]; norm_num; have := hb x; omega
      have hz := Int.eq_zero_of_abs_lt_dvd hd hlt
      omega

#print axioms subset_sum
#print axioms top_exists
end CyclePilotSignedTop
