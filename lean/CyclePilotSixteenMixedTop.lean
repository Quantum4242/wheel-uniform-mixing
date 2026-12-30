import CyclePilotSixteenCentral
import CyclePilotEvenPrimeMask

/-! Stronger Z7 top packing: retain sign classes rather than exact marker
values and reserve the doubled-center classes for the final ternary axis. -/
noncomputable section
namespace CyclePilotSixteenMixed
open Finset CyclePilotEightfoldNarrow CyclePilotSixteenCentral CyclePilotPrimePowerPhysical
open CyclePilotEvenRoot
variable {h : ℕ}
local notation "p" => (2*h+1)

def sameClass (x y : ZMod 7) : Prop := x=y ∨ x= -y
instance (x y : ZMod 7) : Decidable (sameClass x y) := by unfold sameClass; infer_instance

theorem sameClass_sym {x y : ZMod 7} (he : sameClass x y) : sameClass y x := by
  rcases he with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,neg_neg])

private theorem twoPins (h : ℕ) (hh : 3≤h) (i j : Fin h) (hij : i≠j) :
    ∃ f : Fin h→ZMod 7,(∀ a,Allowed (f a)) ∧ f i=2 ∧ f j=3 ∧ ∑ a,f a=2 := by
  classical
  let Q := {x : Fin h // x≠i ∧ x≠j}
  let e : Fin h ≃ Option (Option Q) := {
    toFun := fun a=>if hi:a=i then none else if hj:a=j then some none else some (some ⟨a,hi,hj⟩)
    invFun := fun a=>match a with | none=>i | some none=>j | some (some x)=>x.val
    left_inv := by intro a; dsimp; split_ifs <;> simp_all
    right_inv := by
      intro a
      rcases a with _|(_|x)
      · simp
      · simp [hij.symm]
      · simp [x.property.1,x.property.2]
  }
  have hc : Fintype.card Q+2=h := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_fin,Fintype.card_option] at he
    omega
  obtain ⟨f,hf,hfs⟩ : ∃ f : Q→ZMod 7,(∀ a,Allowed (f a)) ∧ ∑ a,f a=4 := by
    by_cases h1 : Fintype.card Q=1
    · refine ⟨fun _=>4,fun _=>by change Allowed (4:ZMod 7); decide,?_⟩
      simp [h1]
    · let n:=Fintype.card Q-2
      let e' : Q ≃ Fin (n+2) := Fintype.equivOfCardEq (by simp [n]; omega)
      obtain ⟨f,hf,hfs⟩ := allowedSum n 4
      refine ⟨fun a=>f (e' a),fun a=>hf _,?_⟩
      rw [Equiv.sum_comp e',hfs]
  let F : Option (Option Q)→ZMod 7 := fun a=>match a with | none=>2 | some none=>3 | some (some x)=>f x
  refine ⟨fun a=>F (e a),?_,?_,?_,?_⟩
  · intro a
    change Allowed (F (e a))
    rcases he : e a with _|(_|x)
    · change Allowed (2:ZMod 7); decide
    · change Allowed (3:ZMod 7); decide
    · exact hf x
  · simp [e,F]
  · simp [e,F,hij.symm]
  · rw [Equiv.sum_comp e,Fintype.sum_option,Fintype.sum_option]
    simp [F,hfs]
    decide

private theorem g_ne (hp : Nat.Prime p) (hh : 3≤h) (x : ZMod p) :
    g (h:=h) (representative x)≠0 := by
  by_cases he : representative x=0
  · rw [he]; exact g_zero_ne hp (by omega)
  · intro hz
    have hr := rep_le x
    have hv := congrArg ZMod.val hz
    rw [g,if_neg he,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
    exact he hv

/-- Two pinned sign classes: the ordinary exceptional orbit gets 2,
the half-center orbit gets 3, while the center gets 3.
The first projection need not be injective without the color. -/
theorem top_exists (hp : Nat.Prime p) (hh : 3≤h) :
    ∃ (C : ZMod p→ZMod p) (d : ZMod p→ZMod 7),
      (∀ a,C (-a)=C a) ∧ (∀ a,d (-a)=d a) ∧ (∑ a,C a)=0 ∧ (∑ a,d a)=0 ∧
      (∀ a,C a≠0 ∧ Allowed (d a)) ∧
      (∀ a b,C a=C b → sameClass (d a) (d b) → a=b ∨ a= -b) ∧
      (∀ a b,C a= -C b → ¬ sameClass (d a) (d b)) ∧
      (∀ a,C 0=2*C a ∨ C 0= -(2*C a) → ¬ sameClass (d 0) (2*d a)) ∧
      (∀ a,C 0=2*a ∨ C 0= -(2*a) → ¬ sameClass (d 0) (2*W (h:=h) a)) := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let a : ZMod p := g 0
  let b := a/2
  have ha : a≠0 := g_zero_ne hp (by omega)
  have h2 : (2:ZMod p)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    change ((2:ℕ):ZMod p).val=(0:ZMod p).val at hv
    rw [ZMod.val_natCast_of_lt (by omega : 2<p),ZMod.val_zero] at hv
    omega
  have h3 : (3:ZMod p)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    change ((3:ℕ):ZMod p).val=(0:ZMod p).val at hv
    rw [ZMod.val_natCast_of_lt (by omega : 3<p),ZMod.val_zero] at hv
    omega
  have hb : b≠0 := div_ne_zero ha h2
  have hba : 2*b=a := by dsimp [b]; field_simp
  let r:=representative a
  let s:=representative b
  have hr:=rep_le a
  have hs:=rep_le b
  have rep_nz (x : ZMod p) (hx : x≠0) : representative x≠0 := by
    intro he
    rcases cast_representative x with he'|he'
    · rw [he,Nat.cast_zero] at he'; exact hx he'.symm
    · rw [he,Nat.cast_zero] at he'; exact hx (neg_eq_zero.mp he'.symm)
  have hr0:=rep_nz a ha
  have hs0:=rep_nz b hb
  have hrs : r≠s := by
    intro he
    rcases representative_eq_reflect_pair a b he with he|he
    · rw [← he] at hba
      exact ha (by linear_combination hba)
    · have hz : (3:ZMod p)*b=0 := by rw [he] at hba; linear_combination hba
      exact hb ((mul_eq_zero.mp hz).resolve_left h3)
  let i : Fin h:=⟨r-1,by omega⟩
  let j : Fin h:=⟨s-1,by omega⟩
  have hij : i≠j := by intro he; have hv:=congrArg Fin.val he; exact hrs (by dsimp [i,j] at hv; omega)
  obtain ⟨f,hf,hfi,hfj,hfs⟩ := twoPins h hh i j hij
  let D : ℕ→ZMod 7 := fun n=>if hn:0<n ∧ n≤h then f ⟨n-1,by omega⟩ else 3
  have hD0 : D 0=3 := by simp [D]
  have hDr : D r=2 := by simpa [D,show 0<r ∧ r≤h by omega,i] using hfi
  have hDs : D s=3 := by simpa [D,show 0<s ∧ s≤h by omega,j] using hfj
  have hD (n : ℕ) : Allowed (D n) := by unfold D; split_ifs; exact hf _; decide
  have hDsum : ∑ n∈range h,D (n+1)=2 := by
    rw [← hfs,← Fin.sum_univ_eq_sum_range (fun n : ℕ=>D (n+1)) h]
    apply sum_congr rfl
    intro n hn
    have hn' : 0<n.val+1 ∧ n.val+1≤h := by have := n.isLt; omega
    simp [D,hn']
  let C : ZMod p→ZMod p := fun x=>g (representative x)
  let d : ZMod p→ZMod 7 := fun x=>D (representative x)
  have match_r {n : ℕ} (hn : n≤h) (he : a=(n:ZMod p) ∨ a= -(n:ZMod p)) : r=n := by
    rcases he with he|he
    · simpa [r,he] using rep_small n hn
    · simp [r,he,rep_neg,rep_small n hn]
  have match_s {n : ℕ} (hn : n≤h) (he : a=2*(n:ZMod p) ∨ a= -(2*(n:ZMod p))) : s=n := by
    rcases he with he|he
    · have hbe : b=(n:ZMod p) := mul_left_cancel₀ h2 (hba.trans he)
      simpa [s,hbe] using rep_small n hn
    · have hbe : b= -(n:ZMod p) := mul_left_cancel₀ h2 (by simpa [mul_neg] using hba.trans he)
      simp [s,hbe,rep_neg,rep_small n hn]
  have noClass23 : ¬sameClass (2:ZMod 7) 3 := by decide
  have noClass32 : ¬sameClass (3:ZMod 7) 2 := by decide
  refine ⟨C,d,fun x=>by simp [C,rep_neg],fun x=>by simp [d,rep_neg],g_sum,?_,?_,?_,?_,?_,?_⟩
  · change ∑ x : ZMod p,D (representative x)=0
    rw [rep_sum,hD0,hDsum]
    decide
  · exact fun x=>⟨g_ne hp hh x,hD _⟩
  · intro x y hC hcl
    have hx:=rep_le x
    have hy:=rep_le y
    apply representative_eq_reflect_pair x y
    by_cases hx0 : representative x=0 <;> by_cases hy0 : representative y=0
    · omega
    · have he : a=(representative y:ZMod p) := by simpa [C,hx0,g,hy0,a] using hC
      have hr' := match_r hy (Or.inl he)
      exact False.elim (noClass32 (by simpa [d,hx0,← hr',hD0,hDr] using hcl))
    · have he : a=(representative x:ZMod p) := by simpa [C,hy0,g,hx0,a] using hC.symm
      have hr' := match_r hx (Or.inl he)
      exact False.elim (noClass23 (by simpa [d,hy0,← hr',hD0,hDr] using hcl))
    · exact g_noncentral_inj hx hy hx0 hy0 hC
  · intro x y hC hcl
    have hx:=rep_le x
    have hy:=rep_le y
    by_cases hx0 : representative x=0 <;> by_cases hy0 : representative y=0
    · exact g_neg_self_ne hp (by omega) (by simpa [C,hx0,hy0] using hC)
    · have he : a= -(representative y:ZMod p) := by simpa [C,hx0,g,hy0,a] using hC
      have hr' := match_r hy (Or.inr he)
      exact noClass32 (by simpa [d,hx0,← hr',hD0,hDr] using hcl)
    · have he' := congrArg Neg.neg hC
      have he : a= -(representative x:ZMod p) := by simpa [C,hy0,g,hx0,a] using he'.symm
      have hr' := match_r hx (Or.inr he)
      exact noClass23 (by simpa [d,hy0,← hr',hD0,hDr] using hcl)
    · exact g_noncentral_ne_neg hx hy hx0 hy0 hC
  · intro x he hcl
    have hC0 : C 0=a := by simp [C,representative,a]
    have hd0 : d 0=3 := by simp [d,representative,hD0]
    by_cases hx0 : representative x=0
    · have hCx : C x=a := by simp [C,hx0,a]
      rw [hC0,hCx] at he
      rcases he with he|he
      · exact ha (by linear_combination -he)
      · exact ha ((mul_eq_zero.mp (show (3:ZMod p)*a=0 by linear_combination he)).resolve_left h3)
    · have he' : a=2*(representative x:ZMod p) ∨ a= -(2*(representative x:ZMod p)) := by rw [hC0] at he; simpa [C,g,hx0] using he
      have hs' := match_s (rep_le x) he'
      have hdx : d x=3 := by simp [d,← hs',hDs]
      rw [hd0,hdx] at hcl
      exact (by decide : ¬sameClass (3:ZMod 7) (2*3)) hcl
  · intro x he hcl
    have hC0 : C 0=a := by simp [C,representative,a]
    have hd0 : d 0=3 := by simp [d,representative,hD0]
    have hx : x≠0 := by intro hz; subst x; rcases he with he|he <;> apply ha <;> simpa [hC0] using he
    have hw := W_nonzero_digit x hx
    rw [hd0] at hcl
    exact (by decide : ∀ y : ZMod 7,y=1 ∨ y=-1 → ¬sameClass (3:ZMod 7) (2*y)) _ hw hcl

#print axioms top_exists
end CyclePilotSixteenMixed
