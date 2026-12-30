import CyclePilotExceptionOverlap
import CyclePilotOddChargeSeparation

/-! Exact ordinary and anomalous row formula from the exceptional-pair
classification. Works for each fixed symmetric regular subset. -/
noncomputable section
namespace CyclePilotExceptionRowFormula
open scoped BigOperators
open Finset CyclePilotExceptionOverlap
variable {m p : ℕ} [NeZero m] [NeZero p]

theorem unique_reflection (n : ℕ) [NeZero n] (ho : Odd n) (d : ZMod n) :
    ∃ u : ZMod n, ∀ x, x+d= -x ↔ x=u := by
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime 2 n).2 ho.coprime_two_left
  have hv' : (v:ZMod n)=2 := by exact_mod_cast hv
  let u := (↑v⁻¹ : ZMod n) * (-d)
  have hu : (2:ZMod n)*u= -d := by
    rw [← hv']
    simp [u,← mul_assoc]
  refine ⟨u,fun x=>⟨?_,?_⟩⟩
  · intro hx
    have h : (2:ZMod n)*x=2*u := by linear_combination hx-hu
    rw [← hv'] at h
    have he := congrArg (fun y : ZMod n => (↑v⁻¹:ZMod n)*y) h
    simpa [← mul_assoc] using he
  · rintro rfl
    linear_combination hu

def differenceTarget (R : Finset (ZMod p)) (B : ZMod m→ZMod m→ℂ)
    (x y : ZMod m×ZMod p) : ℂ :=
  if x.2∈R ∧ y.2∈R then B x.1 y.1
  else if x=y ∨ x= -y then 1 else 0

def sumTarget (R : Finset (ZMod p)) (B : ZMod m→ZMod m→ℂ)
    (x y : ZMod m×ZMod p) : ℂ :=
  if x.2∈R ∧ y.2∈R then B x.1 y.1 else 0

theorem sum_regular (R : Finset (ZMod p)) (B : ZMod m→ℂ) (v : ZMod p) :
    (∑ i : ZMod m, ∑ c : ZMod p, if c∈R ∧ c+v∈R then B i else 0)=
      (overlap R v:ℂ)*∑ i,B i := by
  have h (i : ZMod m) :
      (∑ c : ZMod p, if c∈R ∧ c+v∈R then B i else 0)= (overlap R v:ℂ)*B i := by
    unfold overlap
    push_cast
    rw [sum_mul]
    apply sum_congr rfl
    intro c _
    split_ifs <;> simp
  simp_rw [h,← mul_sum]

theorem fixed_difference_row (hm : Odd m) (hp : Odd p) (R : Finset (ZMod p))
    (hR : ∀ c,-c∈R ↔ c∈R) (B : ZMod m→ZMod m→ℂ)
    (h : ZMod m) (v : ZMod p) (hd : h≠0 ∨ v≠0) :
    ∃ b : ZMod p, b+v= -b ∧
      (∑ i : ZMod m,∑ c : ZMod p,differenceTarget R B (i+h,c+v) (i,c))=
        (overlap R v:ℂ)*(∑ i,B (i+h) i) + if b∈R then 0 else 1 := by
  classical
  obtain ⟨a,ha⟩ := unique_reflection m hm h
  obtain ⟨b,hb⟩ := unique_reflection p hp v
  refine ⟨b,(hb b).2 rfl,?_⟩
  have hes (i : ZMod m) (c : ZMod p) :
      ((i+h,c+v):ZMod m×ZMod p)≠(i,c) := by
    intro hh
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    have he1 : h=0 := by simpa using h1
    have he2 : v=0 := by simpa using h2
    exact hd.elim (fun h=>h he1) (fun h=>h he2)
  have hneg (i : ZMod m) (c : ZMod p) :
      ((i+h,c+v):ZMod m×ZMod p)= -(i,c) ↔ i=a ∧ c=b := by
    change (i+h,c+v)=(-i,-c) ↔ _
    rw [Prod.mk.injEq,ha i,hb c]
  have ht (i : ZMod m) (c : ZMod p) :
      differenceTarget R B (i+h,c+v) (i,c) =
        (if c∈R ∧ c+v∈R then B (i+h) i else 0) +
        (if i=a ∧ c=b ∧ b∉R then 1 else 0) := by
    unfold differenceTarget
    simp only [hes i c,false_or,hneg i c]
    by_cases hc : c∈R ∧ c+v∈R
    · rw [if_pos ⟨hc.2,hc.1⟩,if_pos hc]
      have hn : ¬(i=a ∧ c=b ∧ b∉R) := fun he=>he.2.2 (he.2.1 ▸ hc.1)
      rw [if_neg hn,add_zero]
    · have hc' : ¬(c+v∈R ∧ c∈R) := fun he=>hc ⟨he.2,he.1⟩
      rw [if_neg hc',if_neg hc,zero_add]
      by_cases hh : i=a ∧ c=b
      · have hbR : b∉R := by
          intro he
          apply hc
          have hc' : c∈R := hh.2.symm ▸ he
          refine ⟨hc',?_⟩
          rw [hh.2,(hb b).2 rfl]
          exact (hR b).2 he
        rw [if_pos hh,if_pos ⟨hh.1,hh.2,hbR⟩]
      · rw [if_neg hh,if_neg (fun he=>hh ⟨he.1,he.2.1⟩)]
  simp_rw [ht,sum_add_distrib]
  rw [sum_regular R (fun i=>B (i+h) i) v]
  by_cases hbr:b∈R
  · simp [hbr]
  · rw [if_neg hbr]
    have hh (x : ZMod m) :
        (∑ c : ZMod p, if x=a ∧ c=b ∧ b∉R then (1:ℂ) else 0) = if x=a then 1 else 0 := by
      by_cases hx:x=a
      · simp only [hx,hbr,not_false_eq_true,true_and,and_true,ite_true]
        simp
      · simp [hx]
    simp_rw [hh]
    simp

theorem fixed_sum_row (R : Finset (ZMod p)) (B : ZMod m→ZMod m→ℂ)
    (h : ZMod m) (v : ZMod p) :
    (∑ i : ZMod m,∑ c : ZMod p,sumTarget R B (i+h,c+v) (i,c))=
      (overlap R v:ℂ)*∑ i,B (i+h) i := by
  have he (i : ZMod m) (c : ZMod p) :
      sumTarget R B (i+h,c+v) (i,c)=if c∈R ∧ c+v∈R then B (i+h) i else 0 := by
    simp [sumTarget,and_comm]
  simp_rw [he]
  exact sum_regular R (fun i=>B (i+h) i) v

#print axioms unique_reflection
#print axioms sum_regular
#print axioms fixed_difference_row
#print axioms fixed_sum_row
end CyclePilotExceptionRowFormula
