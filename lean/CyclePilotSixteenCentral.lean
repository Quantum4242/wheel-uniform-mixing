import CyclePilotNarrowCentral
import CyclePilotDyadicMarkers
/-! Central cosine labels for the sixteenfold prime-power family.
The tighter Z7 marker leaves two free nonzero coordinates whose sumset
is the entire Z7, with explicit p=3,5 exceptions. -/
noncomputable section
namespace CyclePilotSixteenCentral
open scoped BigOperators
open Finset CyclePilotEightfoldNarrow CyclePilotPrimePowerPhysical
open CyclePilotEvenRoot
variable {h : ℕ}
local notation "p" => (2*h+1)
local notation "B" => (ZMod p×ZMod 7)

def W (b : ZMod p) : ZMod 7 := (evenPrimeMask b : ℤ)
def Allowed (x : ZMod 7) : Prop := x=2 ∨ x=3 ∨ x=4 ∨ x=5
instance (x : ZMod 7) : Decidable (Allowed x) := by unfold Allowed; infer_instance
theorem allowedSum (n : ℕ) (s : ZMod 7) :
    ∃ f : Fin (n+2)→ZMod 7,(∀ j,Allowed (f j)) ∧ ∑ j,f j=s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x,y,hx,hy,hs⟩ := (by decide : ∀ s : ZMod 7,∃ x y,Allowed x ∧ Allowed y ∧ x+y=s) s
    refine ⟨Fin.cons x (fun _ => y),?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa using hx
      · simpa using hy
    · simpa [Fin.sum_univ_succ] using hs
  | succ n ih =>
    obtain ⟨f,hf,hs⟩ := ih (s-2)
    refine ⟨Fin.cons 2 f,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa using (by decide : Allowed 2)
      · simpa using hf j
    · simp [Fin.sum_univ_succ,hs]

theorem pinnedSum7 (h : ℕ) (hh : 3≤h) (i : Fin h) :
    ∃ f : Fin h→ZMod 7,(∀ j,Allowed (f j)) ∧ f i=3 ∧ ∑ j,f j=6 := by
  classical
  obtain ⟨n,hn⟩ : ∃ n,h=n+3 := ⟨h-3,by omega⟩
  subst h
  obtain ⟨f,hf,hs⟩ := allowedSum n 3
  let F : Fin (n+3)→ZMod 7 := Fin.cons 3 f
  let e := Equiv.swap (0:Fin (n+3)) i
  refine ⟨fun j => F (e j),?_,?_,?_⟩
  · intro j
    apply Fin.cases (motive:=fun j => Allowed (F j)) (by simpa [F] using (by decide : Allowed 3)) (fun z => by simpa [F] using hf z)
  · simp [e,F]
  · rw [Fintype.sum_equiv e _ F (by intro j; rfl)]
    rw [Fin.sum_univ_succ]
    simp [F,hs]
    decide

theorem W_nonzero_digit (x : ZMod p) (hx : x≠0) : W x=1 ∨ W x=-1 := by
  have hr0 : representative x≠0 := by
    intro he
    rcases cast_representative x with he'|he'
    · rw [he,Nat.cast_zero] at he'; exact hx he'.symm
    · rw [he,Nat.cast_zero] at he'; exact hx (neg_eq_zero.mp he'.symm)
  unfold W evenPrimeMask maskAt unitSign
  rw [if_neg hr0]
  split_ifs <;> decide
theorem central_exists7 (hp : Nat.Prime p) (hh : 3≤h) :
    ∃ C : ZMod p→B, (∀ a,C (-a)=C a) ∧
      (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧
      (∀ a b,C a≠ -C b) ∧ (∀ a, (C a).2≠0 ∧ (C a).2≠W (C a).1 ∧ (C a).2≠ -W (C a).1) ∧ ∑ a,C a=0 := by
  classical
  let a : ZMod p := g 0
  let r := representative a
  have hr : r≤h := rep_le a
  have hr0 : r≠0 := by
    intro he
    rcases cast_representative a with he'|he'
    · change (r:ZMod p)=a at he'
      rw [he,Nat.cast_zero] at he'
      have hzero : a=0 := he'.symm
      exact g_zero_ne hp (by omega) hzero
    · change (r:ZMod p)= -a at he'
      rw [he,Nat.cast_zero] at he'
      have hzero : -a=0 := he'.symm
      exact g_zero_ne hp (by omega) (neg_eq_zero.mp hzero)
  let i : Fin h := ⟨r-1,by omega⟩
  let v : ZMod 7 := 3
  obtain ⟨u,hu,hui,hus⟩ := pinnedSum7 h hh i
  let U : ℕ→ZMod 7 := fun j => if he : 0<j ∧ j≤h then u ⟨j-1,by omega⟩ else 2
  have hU0 : U 0=2 := by simp [U]
  have hU (j : ℕ) : Allowed (U j) := by
    unfold U
    split_ifs
    · exact hu _
    · decide
  have hUr : U r=3 := by simpa [U,show 0<r ∧ r≤h by omega,i] using hui
  have hUs : ∑ j ∈ Finset.range h,U (j+1)=6 := by
    rw [← hus,← Fin.sum_univ_eq_sum_range (fun j : ℕ => U (j+1)) h]
    apply sum_congr rfl
    intro j hj
    have h' : 0<j.val+1 ∧ j.val+1≤h := by have := j.isLt; omega
    simp [U,h']
  let C : ZMod p→B := fun c => (g (representative c),U (representative c))
  have hCref (c : ZMod p) : C (-c)=C c := by simp [C,rep_neg]
  have hmatch {s : ℕ} (hs : s≤h) (he : a=(s:ZMod p) ∨ a= -(s:ZMod p)) : r=s := by
    rcases he with he|he
    · simpa [r,he] using rep_small s hs
    · simp [r,he,rep_neg,rep_small s hs]
  have hrepp (x y : ℕ) (hx : x≤h) (hy : y≤h)
      (he : (g (h:=h) x,U x)=(g y,U y)) : x=y := by
    have hg := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    by_cases hx0 : x=0 <;> by_cases hy0 : y=0
    · omega
    · subst x
      have he' : a=(y:ZMod p) := by simpa [a,g,hy0] using hg
      have hyr := hmatch hy (Or.inl he')
      rw [← hyr,hU0,hUr] at ht
      exact False.elim ((by decide : (2:ZMod 7)≠3) ht)
    · subst y
      have he' : a=(x:ZMod p) := by simpa [a,g,hx0] using hg.symm
      have hxr := hmatch hx (Or.inl he')
      rw [← hxr,hU0,hUr] at ht
      exact False.elim ((by decide : (3:ZMod 7)≠2) ht)
    · exact g_noncentral_inj hx hy hx0 hy0 hg
  have hrepn (x y : ℕ) (hx : x≤h) (hy : y≤h) :
      (g (h:=h) x,U x)≠ -(g y,U y) := by
    intro he
    have hg := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    by_cases hx0 : x=0 <;> by_cases hy0 : y=0
    · subst x; subst y; exact g_neg_self_ne hp (by omega) hg
    · subst x
      have he' : a= -(y:ZMod p) := by simpa [a,g,hy0] using hg
      have hyr := hmatch hy (Or.inr he')
      simp only [Prod.snd_neg] at ht
      rw [← hyr,hU0,hUr] at ht
      exact (by decide : (2:ZMod 7)≠ -3) ht
    · subst y
      have he' : a= -(x:ZMod p) := by
        have he'' := congrArg Neg.neg hg
        simpa [a,g,hx0] using he''.symm
      have hxr := hmatch hx (Or.inr he')
      simp only [Prod.snd_neg] at ht
      rw [← hxr,hU0,hUr] at ht
      exact (by decide : (3:ZMod 7)≠ -2) ht
    · exact g_noncentral_ne_neg hx hy hx0 hy0 hg
  refine ⟨C,hCref,?_,?_,?_,?_⟩
  · intro x y
    constructor
    · intro he
      exact representative_eq_reflect_pair x y (hrepp _ _ (rep_le x) (rep_le y) he)
    · rintro (rfl|rfl)
      · rfl
      · exact hCref _
  · intro x y
    exact hrepn _ _ (rep_le x) (rep_le y)
  · intro c
    have hg : g (h:=h) (representative c)≠0 := by
      by_cases he : representative c=0
      · rw [he]; exact g_zero_ne hp (by omega)
      · intro hzero
        have hrep := rep_le c
        have hval := congrArg ZMod.val hzero
        rw [g,if_neg he,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hval
        exact he hval
    have hW := W_nonzero_digit (g (representative c)) hg
    have hU' := hU (representative c)
    change U (representative c)≠0 ∧ U (representative c)≠W (g (representative c)) ∧ U (representative c)≠ -W (g (representative c))
    exact (by decide : ∀ x y : ZMod 7,Allowed x → (y=1 ∨ y=-1) → x≠0 ∧ x≠y ∧ x≠ -y) _ _ hU' hW
  · apply Prod.ext
    · simpa [C,Prod.fst_sum,g_sum]
    · simp only [C,Prod.snd_sum,Prod.snd_zero]
      rw [rep_sum,hU0,hUs]
      decide

def C3 (a : ZMod 3) : ZMod 3×ZMod 7 := if a=0 then (1,3) else (1,2)
def C5 (a : ZMod 5) : ZMod 5×ZMod 7 := if a=0 then (3,2) else if a=1 ∨ a=-1 then (0,1) else (1,-2)
theorem central_exists3 :
    ∃ C : ZMod 3→ZMod 3×ZMod 7, (∀ a,C (-a)=C a) ∧
      (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧ (∀ a b,C a≠ -C b) ∧
      (∀ a,(C a).2≠0 ∧ (C a).2≠W (h:=1) (C a).1 ∧ (C a).2≠ -W (h:=1) (C a).1) ∧ ∑ a,C a=0 := by
  exact ⟨C3,by decide,by decide,by decide,by decide,by decide⟩
theorem central_exists5 :
    ∃ C : ZMod 5→ZMod 5×ZMod 7, (∀ a,C (-a)=C a) ∧
      (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧ (∀ a b,C a≠ -C b) ∧
      (∀ a,(C a).2≠0 ∧ (C a).2≠W (h:=2) (C a).1 ∧ (C a).2≠ -W (h:=2) (C a).1) ∧ ∑ a,C a=0 := by
  exact ⟨C5,by decide,by decide,by decide,by decide,by decide⟩

#print axioms central_exists7
#print axioms central_exists3
#print axioms central_exists5
end CyclePilotSixteenCentral
