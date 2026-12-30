import CyclePilotPrimePowerPhysical
import CyclePilotHarmonicMask
/-! Signed central top packing in the narrow group ZMod p × ZMod 3. -/
noncomputable section
namespace CyclePilotEightfoldNarrow
open scoped BigOperators
open Finset CyclePilotPrimePowerPhysical
variable {h : ℕ}
local notation "p" => (2*h+1)
local notation "B" => (ZMod p×ZMod 3)
theorem rep_neg (a : ZMod p) : representative (-a)=representative a := by
  have ha := ZMod.val_lt a
  unfold representative
  rw [val_neg_reflect]
  unfold CyclePilotReduction.reflectExponent
  by_cases hz : a.val=0
  · simp [hz]
  · rw [if_neg hz,show p-(p-a.val)=a.val by omega,min_comm]

theorem rep_small (r : ℕ) (hr : r≤h) :
    representative (r:ZMod p)=r := by
  unfold representative
  rw [ZMod.val_natCast_of_lt (by omega : r<p),min_eq_left (by omega)]

theorem rep_sum {D : Type*} [AddCommMonoid D] (f : ℕ→D) :
    ∑ a : ZMod p,f (representative a)= f 0 + 2 • ∑ j ∈ Finset.range h,f (j+1) := by
  classical
  calc
    _ = ∑ j : Fin p, f (min j.val (p-j.val)) :=
      Fintype.sum_equiv (ZMod.finEquiv p).toEquiv.symm _ _ (by intro c; rfl)
    _ = ∑ j ∈ Finset.range p, f (min j (p-j)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => f (min j (p-j))) p
    _ = _ := by
      rw [show p=(h+1)+h by omega,Finset.sum_range_add]
      have he₁ : ∑ j ∈ Finset.range (h+1), f (min j ((h+1+h)-j)) =
          ∑ j ∈ Finset.range (h+1), f j := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_left (by omega)]
      have he₂ : ∑ j ∈ Finset.range h, f (min (h+1+j) ((h+1+h)-(h+1+j))) =
          ∑ j ∈ Finset.range h, f (h-j) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_right (by omega),show (h+1+h)-(h+1+j)=h-j by omega]
      rw [he₁,he₂,Finset.sum_range_succ']
      have href : ∑ j ∈ Finset.range h,f (h-j) =
          ∑ j ∈ Finset.range h,f (j+1) := by
        rw [← Finset.sum_range_reflect (fun j => f (j+1)) h]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show h-j=h-1-j+1 by omega]
      rw [href,two_nsmul]
      ac_rfl

theorem rep_le (a : ZMod p) : representative a≤h :=
  by have := representative_half (show Odd p from ⟨h,by ring⟩) a; omega

def g (r : ℕ) : ZMod p := if r=0 then -(h:ZMod p)*((h:ZMod p)+1) else (r:ZMod p)

theorem g_sum : ∑ a : ZMod p,g (h:=h) (representative a)=0 := by
  rw [rep_sum]
  simp only [g,if_true,Nat.succ_ne_zero,if_false,two_nsmul]
  have hsum : 2 * ∑ j ∈ Finset.range h, (j+1) = h*(h+1) := by
    induction h with
    | zero => simp
    | succ h ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
  have hs := congrArg (fun n : ℕ => (n:ZMod p)) hsum
  push_cast at hs ⊢
  linear_combination hs

theorem g_zero_ne (hp : Nat.Prime p) (hh : 0<h) : g (h:=h) 0≠0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h1 : (h:ZMod p)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : h<p),ZMod.val_zero] at hv
    omega
  have h2 : ((h+1:ℕ):ZMod p)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : h+1<p),ZMod.val_zero] at hv
    omega
  simp [g,h1,show (h:ZMod p)+1≠0 by exact_mod_cast h2]

theorem g_noncentral_inj {r s : ℕ} (hr : r≤h) (hs : s≤h) (hr0 : r≠0) (hs0 : s≠0)
    (he : g (h:=h) r=g s) : r=s := by
  have hv := congrArg ZMod.val he
  simpa only [g,if_neg hr0,if_neg hs0,ZMod.val_natCast_of_lt (by omega : r<p),ZMod.val_natCast_of_lt (by omega : s<p)] using hv

theorem g_noncentral_ne_neg {r s : ℕ} (hr : r≤h) (hs : s≤h) (hr0 : r≠0) (hs0 : s≠0) :
    g (h:=h) r≠ -g s := by
  intro he
  have he' : ((r+s:ℕ):ZMod p)=0 := by
    push_cast
    have he'' : (r:ZMod p)= -(s:ZMod p) := by simpa [g,hr0,hs0] using he
    rw [he'',neg_add_cancel]
  have hv := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt (by omega : r+s<p),ZMod.val_zero] at hv
  omega

theorem g_neg_self_ne (hp : Nat.Prime p) (hh : 0<h) :
    g (h:=h) 0≠ -g 0 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  intro he
  have hz : (2:ZMod p)*g 0=0 := by linear_combination he
  have h2 : (2:ZMod p)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  exact g_zero_ne hp hh ((mul_eq_zero.mp hz).resolve_left h2)

/-- One pinned nonzero coordinate leaves arbitrary sums obtainable with the
other at least two nonzero ternary coordinates. -/
theorem pinnedSum (h : ℕ) (hh : 3≤h) (i : Fin h) (v : ZMod 3) (hv : v≠0)
    (s : ZMod 3) : ∃ f : Fin h→ZMod 3,(∀ j,f j≠0) ∧ f i=v ∧ ∑ j,f j=s := by
  classical
  obtain ⟨n,hn⟩ : ∃ n, h=n+3 := ⟨h-3,by omega⟩
  subst h
  obtain ⟨f,hf,hs⟩ := CyclePilotHarmonicMask.nonzeroSum n (2:ZMod 3) (by decide) (by decide) (s-v)
  let F : Fin (n+3)→ZMod 3 := Fin.cons v f
  let e := Equiv.swap (0:Fin (n+3)) i
  refine ⟨fun j => F (e j),?_,?_,?_⟩
  · intro j
    apply Fin.cases (motive:=fun j => F j≠0) (by simpa [F] using hv) (fun z => by simpa [F] using hf z)
  · simp [e,F]
  · rw [Fintype.sum_equiv e _ F (by intro j; rfl)]
    rw [Fin.sum_univ_succ]
    simp [F,hs]

theorem central_exists (hp : Nat.Prime p) (hh : 3≤h) :
    ∃ C : ZMod p→B, (∀ a,C (-a)=C a) ∧
      (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧
      (∀ a b,C a≠ -C b) ∧ (∀ a,(C a).2≠0) ∧ ∑ a,C a=0 := by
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
  let v : ZMod 3 := if a=(r:ZMod p) then -1 else 1
  have hv : v≠0 := by unfold v; split_ifs <;> decide
  obtain ⟨u,hu,hui,hus⟩ := pinnedSum h hh i v hv 1
  let U : ℕ→ZMod 3 := fun j => if he : 0<j ∧ j≤h then u ⟨j-1,by omega⟩ else 1
  have hU0 : U 0=1 := by simp [U]
  have hU (j : ℕ) : U j≠0 := by unfold U; split_ifs <;> simp [hu]
  have hUr : U r=v := by simpa [U,show 0<r ∧ r≤h by omega,i] using hui
  have hUs : ∑ j ∈ Finset.range h,U (j+1)=1 := by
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
      have ha : a=(r:ZMod p) := by simpa [← hyr] using he'
      have hv' : v=-1 := by simp [v,ha]
      rw [hv'] at ht
      exact False.elim ((by decide : (1:ZMod 3)≠ -1) ht)
    · subst y
      have he' : a=(x:ZMod p) := by simpa [a,g,hx0] using hg.symm
      have hxr := hmatch hx (Or.inl he')
      rw [← hxr,hU0,hUr] at ht
      have ha : a=(r:ZMod p) := by simpa [← hxr] using he'
      have hv' : v=-1 := by simp [v,ha]
      rw [hv'] at ht
      exact False.elim ((by decide : (-1:ZMod 3)≠1) ht)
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
      have hne : a≠(r:ZMod p) := by
        intro he''
        have h' : a= -a := he'.trans (congrArg Neg.neg (by simpa [hyr] using he'')).symm
        exact g_neg_self_ne hp (by omega) h'
      have hv' : v=1 := by simp [v,hne]
      simp only [Prod.snd_neg] at ht
      rw [← hyr,hU0,hUr,hv'] at ht
      exact (by decide : (1:ZMod 3)≠ -1) ht
    · subst y
      have he' : a= -(x:ZMod p) := by
        have he'' := congrArg Neg.neg hg
        simpa [a,g,hx0] using he''.symm
      have hxr := hmatch hx (Or.inr he')
      have hne : a≠(r:ZMod p) := by
        intro he''
        have h' : a= -a := he'.trans (congrArg Neg.neg (by simpa [hxr] using he'')).symm
        exact g_neg_self_ne hp (by omega) h'
      have hv' : v=1 := by simp [v,hne]
      simp only [Prod.snd_neg] at ht
      rw [← hxr,hU0,hUr,hv'] at ht
      exact (by decide : (1:ZMod 3)≠ -1) ht
    · exact g_noncentral_ne_neg hx hy hx0 hy0 hg
  refine ⟨C,hCref,?_,?_,fun c => hU _,?_⟩
  · intro x y
    constructor
    · intro he
      exact representative_eq_reflect_pair x y (hrepp _ _ (rep_le x) (rep_le y) he)
    · rintro (rfl|rfl)
      · rfl
      · exact hCref _
  · intro x y
    exact hrepn _ _ (rep_le x) (rep_le y)
  · apply Prod.ext
    · simpa [C,Prod.fst_sum,g_sum]
    · simp only [C,Prod.snd_sum,Prod.snd_zero]
      rw [rep_sum,hU0,hUs]
      decide

def C5 (a : ZMod 5) : ZMod 5 × ZMod 3 :=
  if a=0 then (3,-1) else if a=1 ∨ a=-1 then (0,1) else (1,1)
theorem central_exists5 :
    ∃ C : ZMod 5→ZMod 5×ZMod 3, (∀ a,C (-a)=C a) ∧
      (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧ (∀ a b,C a≠ -C b) ∧
      (∀ a,(C a).2≠0) ∧ ∑ a,C a=0 := by
  exact ⟨C5,by decide,by decide,by decide,by decide,by decide⟩


#print axioms central_exists
#print axioms central_exists5
end CyclePilotEightfoldNarrow
