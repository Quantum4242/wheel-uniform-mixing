import CyclePilotExceptionGrid
import CyclePilotExceptionRowFormula

noncomputable section
namespace CyclePilotExceptionGridCharges
open scoped BigOperators
open Finset CyclePilotExceptionGrid CyclePilotExceptionLayout
open CyclePilotFourier CyclePilotCorrelation CyclePilotOddChargeSeparation
variable {m p : ℕ} [NeZero m] [NeZero (2*m)] [NeZero p]
variable {R K : Type} [Fintype R] [Fintype K] [DecidableEq K] [Nonempty K]

theorem charge_sum_iff (hm : Odd m) (L : Layout p R K) (i j : ZMod m) (b d : ZMod p) :
    cphase L i b+cphase L j d=0 ↔ b∈regSet L ∧ d∈regSet L := by
  obtain ⟨x,rfl⟩ := L.coord.surjective b
  obtain ⟨y,rfl⟩ := L.coord.surjective d
  rcases x with (u|⟨k,f⟩)|r <;> rcases y with (v|⟨l,g⟩)|s
  · cases u; cases v
    rw [cphase_center,cphase_center,L.center_zero]
    exact iff_of_false (CyclePilotExceptionCharges.center_sum_ne_zero hm i j)
      (fun h=>center_not_reg L h.1)
  · cases u
    rw [cphase_center,cphase_ordinary,L.center_zero,add_comm]
    exact iff_of_false (CyclePilotExceptionCharges.ordinary_center_sum_ne_zero hm l _ i)
      (fun h=>center_not_reg L h.1)
  · cases u
    rw [cphase_center,cphase_regular,L.center_zero,add_zero]
    exact iff_of_false (CyclePilotExceptionCharges.center_ne_zero hm i)
      (fun h=>center_not_reg L h.1)
  · cases v
    rw [cphase_ordinary,cphase_center,L.center_zero]
    exact iff_of_false (CyclePilotExceptionCharges.ordinary_center_sum_ne_zero hm k _ j)
      (fun h=>center_not_reg L h.2)
  · rw [cphase_ordinary,cphase_ordinary]
    exact iff_of_false (CyclePilotExceptionCharges.ordinary_sum_ne_zero hm k l _ _)
      (fun h=>ordinary_not_reg L k f h.1)
  · rw [cphase_ordinary,cphase_regular,add_zero]
    exact iff_of_false (CyclePilotExceptionCharges.ordinary_ne_zero k _)
      (fun h=>ordinary_not_reg L k f h.1)
  · cases v
    rw [cphase_regular,cphase_center,L.center_zero,zero_add]
    exact iff_of_false (CyclePilotExceptionCharges.center_ne_zero hm j)
      (fun h=>center_not_reg L h.2)
  · rw [cphase_regular,cphase_ordinary,zero_add]
    exact iff_of_false (CyclePilotExceptionCharges.ordinary_ne_zero l _)
      (fun h=>ordinary_not_reg L l g h.2)
  · rw [cphase_regular,cphase_regular,zero_add]
    simp only [mem_reg]
    exact ⟨fun _=>⟨⟨r,rfl⟩,⟨s,rfl⟩⟩,fun _=>True.intro⟩

def Special (L : Layout p R K) (x y : ZMod m×ZMod p) : Prop :=
  (x.2=0 ∧ y.2≠0 ∧ y.2∉regSet L ∧ y.1=0 ∧
    (x.1=((m/3:ℕ):ZMod m) ∨ x.1= -((m/3:ℕ):ZMod m))) ∨
  (y.2=0 ∧ x.2≠0 ∧ x.2∉regSet L ∧ x.1=0 ∧
    (y.1=((m/3:ℕ):ZMod m) ∨ y.1= -((m/3:ℕ):ZMod m)))

theorem ord_nonzero (L : Layout p R K) (k : K) (f : Fin 2) :
    L.coord (ordinary k f)≠0 := by
  intro hz
  have he := L.coord.injective (hz.trans L.center_zero.symm)
  cases he

theorem ordinary_pair_classification (L : Layout p R K) (i j : ZMod m)
    (k l : K) (a b : Fin 2)
    (h : cphase L i (L.coord (ordinary k a))=cphase L j (L.coord (ordinary l b))) :
    (i,L.coord (ordinary k a))=(j,L.coord (ordinary l b)) ∨
    ((i,L.coord (ordinary k a)):ZMod m×ZMod p)= -(j,L.coord (ordinary l b)) := by
  rw [cphase_ordinary,cphase_ordinary] at h
  obtain ⟨hk,hi⟩ := (CyclePilotExceptionCharges.ordinary_eq _ _ _ _).mp h
  subst l
  fin_cases a <;> fin_cases b
  · left
    simp at hi
    rw [hi]
  · right
    have hh : i= -j := by simpa using hi
    change (i,L.coord (ordinary k 0))=(-j,-L.coord (ordinary k 1))
    rw [hh,L.ordinary_neg k,neg_neg]
  · right
    have hh : i= -j := by simpa using congrArg Neg.neg hi
    change (i,L.coord (ordinary k 1))=(-j,-L.coord (ordinary k 0))
    rw [hh,L.ordinary_neg k]
  · left
    have hh : i=j := by simpa using hi
    rw [hh]

/-- A zero difference charge is either regular, an intrinsic equal/reflected
coordinate, or the isolated third-root/central exception. -/
theorem charge_equal_cases (hm : Odd m) (L : Layout p R K)
    (x y : ZMod m×ZMod p) (he : cphase L x.1 x.2=cphase L y.1 y.2) :
    x.2∈regSet L ∧ y.2∈regSet L ∨ x=y ∨ x= -y ∨ Special L x y := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,d⟩
  obtain ⟨x,rfl⟩ := L.coord.surjective b
  obtain ⟨y,rfl⟩ := L.coord.surjective d
  rcases x with (u|⟨k,f⟩)|r <;> rcases y with (v|⟨l,g⟩)|s
  · cases u;cases v
    change cphase L i (L.coord central)=cphase L j (L.coord central) at he
    rw [cphase_center,cphase_center] at he
    rcases (CyclePilotExceptionCharges.center_eq i j).mp he with h|h
    · right;left; exact Prod.ext h rfl
    · right;right;left
      change (i,L.coord central)=(-j,-L.coord central)
      rw [h,L.center_zero,neg_zero]
  · cases u
    change cphase L i (L.coord central)=cphase L j (L.coord (ordinary l g)) at he
    rw [cphase_center,cphase_ordinary] at he
    obtain ⟨_,hj,_,hi⟩ := CyclePilotExceptionCharges.ordinary_eq_center hm l _ i he.symm
    have hj0 : j=0 := by by_cases hg:g=0 <;> simpa [hg] using hj
    right;right;right;left
    exact ⟨L.center_zero,ord_nonzero L l g,ordinary_not_reg L l g,hj0,hi⟩
  · cases u
    rw [cphase_center,cphase_regular] at he
    exact False.elim (CyclePilotExceptionCharges.center_ne_zero hm i he)
  · cases v
    change cphase L i (L.coord (ordinary k f))=cphase L j (L.coord central) at he
    rw [cphase_ordinary,cphase_center] at he
    obtain ⟨_,hi,_,hj⟩ := CyclePilotExceptionCharges.ordinary_eq_center hm k _ j he
    have hi0 : i=0 := by by_cases hf:f=0 <;> simpa [hf] using hi
    right;right;right;right
    exact ⟨L.center_zero,ord_nonzero L k f,ordinary_not_reg L k f,hi0,hj⟩
  · change cphase L i (L.coord (ordinary k f))=cphase L j (L.coord (ordinary l g)) at he
    rcases ordinary_pair_classification L i j k l f g he with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [cphase_ordinary,cphase_regular] at he
    exact False.elim (CyclePilotExceptionCharges.ordinary_ne_zero k _ he)
  · cases v
    rw [cphase_regular,cphase_center] at he
    exact False.elim (CyclePilotExceptionCharges.center_ne_zero hm j he.symm)
  · rw [cphase_regular,cphase_ordinary] at he
    exact False.elim (CyclePilotExceptionCharges.ordinary_ne_zero l _ he.symm)
  · exact Or.inl ⟨(mem_reg L _).2 ⟨r,rfl⟩,(mem_reg L _).2 ⟨s,rfl⟩⟩

#print axioms charge_sum_iff
#print axioms ordinary_pair_classification
#print axioms charge_equal_cases
end CyclePilotExceptionGridCharges
