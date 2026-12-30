import CyclePilotExceptionLayout
import CyclePilotExceptionCharges
import CyclePilotAuxiliaryPairMoments

noncomputable section
namespace CyclePilotExceptionGrid
open scoped BigOperators
open Finset CyclePilotExceptionLayout CyclePilotOddChargeSeparation
open CyclePilotFourier CyclePilotCorrelation
variable {m p : ℕ} [NeZero m] [NeZero p] {R K : Type} [Fintype R] [Fintype K] [DecidableEq K]

def regSet (L : Layout p R K) : Finset (ZMod p) :=
  Finset.univ.image (fun r:R=>L.coord (regular r))

theorem mem_reg (L : Layout p R K) (b : ZMod p) :
    b∈regSet L ↔ ∃ r:R,b=L.coord (regular r) := by simp [regSet,eq_comm]

theorem reg_reflect (L : Layout p R K) (b : ZMod p) : -b∈regSet L ↔ b∈regSet L := by
  rw [mem_reg,mem_reg]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨s,hs⟩ := L.regular_neg r
    exact ⟨s,by rw [hs,← hr,neg_neg]⟩
  · rintro ⟨r,hr⟩
    obtain ⟨s,hs⟩ := L.regular_neg r
    exact ⟨s,by rw [hs,hr]⟩

theorem reg_card (L : Layout p R K) : (regSet L).card=Fintype.card R := by
  unfold regSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro r s h
    exact Sum.inr.inj (L.coord.injective h)

theorem center_not_reg (L : Layout p R K) : (0:ZMod p)∉regSet L := by
  intro h
  obtain ⟨r,hr⟩ := (mem_reg L 0).mp h
  have he := L.coord.injective (L.center_zero.trans hr)
  cases he

theorem ordinary_not_reg (L : Layout p R K) (k : K) (b : Fin 2) :
    L.coord (ordinary k b)∉regSet L := by
  intro h
  obtain ⟨r,hr⟩ := (mem_reg L _).mp h
  have he := L.coord.injective hr
  cases he

def bphase (L : Layout p R K) (z : ZMod m→Circle) (i : ZMod m) (b : ZMod p) : Circle :=
  (form (fun x=>Additive.ofMul (z x)) (fun _ _=>0) i (L.coord.symm b)).toMul

def cphase (L : Layout p R K) (i : ZMod m) (b : ZMod p) : K→ℂ :=
  form (fun _=>0) CyclePilotExceptionCharges.ordinary i (L.coord.symm b)

theorem bphase_regular (L : Layout p R K) (z : ZMod m→Circle) (i : ZMod m) (r : R) :
    bphase L z i (L.coord (regular r))=z i := by simp [bphase,form]

theorem bphase_ordinary (L : Layout p R K) (z : ZMod m→Circle) (i : ZMod m) (k : K) (b : Fin 2) :
    bphase L z i (L.coord (ordinary k b))=1 := by
  by_cases h:b=0 <;> simp [bphase,form,h]

theorem bphase_center (L : Layout p R K) (z : ZMod m→Circle) (i : ZMod m) :
    bphase L z i (L.coord central)=z i ^ (-(Fintype.card R:ℤ)) := by
  simp [bphase,form,zpow_neg]

theorem cphase_regular (L : Layout p R K) (i : ZMod m) (r : R) :
    cphase L i (L.coord (regular r))=0 := by simp [cphase,form]

theorem cphase_ordinary (L : Layout p R K) (i : ZMod m) (k : K) (b : Fin 2) :
    cphase L i (L.coord (ordinary k b)) =
      CyclePilotExceptionCharges.ordinary k (if b=0 then i else -i) := by
  by_cases h:b=0 <;> simp [cphase,form,h]

theorem cphase_center (L : Layout p R K) (i : ZMod m) :
    cphase L i (L.coord central)=CyclePilotExceptionCharges.center i := by
  funext l
  simp only [cphase,Equiv.symm_apply_apply,central,form,nsmul_zero,neg_zero,zero_sub,
    Pi.neg_apply,Finset.sum_apply,Pi.add_apply,CyclePilotExceptionCharges.center]
  congr 1
  calc
    _ = (CyclePilotExceptionCharges.ordinary l i l+CyclePilotExceptionCharges.ordinary l (-i) l) := by
      apply Finset.sum_eq_single l
      · intro k _ hk
        simp [CyclePilotExceptionCharges.ordinary,Ne.symm hk]
      · simp
    _ = (lam i:ℂ) := by
      simp only [CyclePilotExceptionCharges.ordinary,ite_true]
      exact eigenvalue_real i

theorem bphase_reflect (L : Layout p R K) (z : ZMod m→Circle)
    (hz : ∀ i,z (-i)=z i) (i : ZMod m) (b : ZMod p) :
    bphase L z (-i) (-b)=bphase L z i b := by
  unfold bphase
  exact congrArg (fun a : Additive Circle=>a.toMul)
    (array_reflect L (fun x : ZMod m=>Additive.ofMul (z x)) (fun _ _=>(0:Additive Circle))
      (fun x=>congrArg (fun a : Circle=>Additive.ofMul a) (hz x)) i b)

theorem cphase_reflect (L : Layout p R K) (i : ZMod m) (b : ZMod p) :
    cphase L (-i) (-b)=cphase L i b := by
  exact array_reflect L _ _ (fun _=>rfl) i b

#print axioms reg_reflect
#print axioms bphase_center
#print axioms cphase_center
#print axioms bphase_reflect
#print axioms cphase_reflect
end CyclePilotExceptionGrid
