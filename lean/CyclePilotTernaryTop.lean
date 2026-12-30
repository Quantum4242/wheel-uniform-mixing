import CyclePilotTernaryOmitted

/-! Complement top label in ZMod (2h−1), with required distinguished
value -2 and excluded value 1. No top-field hypothesis. -/
noncomputable section
namespace CyclePilotTernary
open Finset CyclePilotReflectionAxis
open scoped Classical
variable {M : ℕ} [NeZero M]

theorem inv_two (h : ℕ) (hh : 3 ≤ h) (hM : M=2*h-1) :
    (h:ZMod M)*2 = 1 := by
  have hn : h*2=M+1 := by omega
  calc
    _ = ((h*2:ℕ):ZMod M) := by push_cast; rfl
    _ = 1 := by rw [hn,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

theorem cancel_neg_two (h : ℕ) (hh : 3 ≤ h) (hM : M=2*h-1) :
    Function.Injective (fun x : ZMod M => (-2)*x) := by
  intro x y he
  have h' := congrArg (fun z : ZMod M => -(h:ZMod M)*z) he
  simpa only [← mul_assoc,neg_mul_neg,inv_two h hh hM,one_mul] using h'

theorem sum_mod_zero (h : ℕ) (hh : 3 ≤ h) (hM : M=2*h-1) :
    ∑ x : ZMod M, x = 0 := by
  have hneg : (∑ x : ZMod M, -x) = ∑ x : ZMod M,x :=
    Equiv.sum_comp (Equiv.neg (ZMod M)) id
  rw [sum_neg_distrib] at hneg
  let s := ∑ x : ZMod M,x
  have ht : (2:ZMod M)*s = 0 := by
    rw [two_mul]
    calc
      s+s = -s+s := congrArg (fun z => z+s) hneg.symm
      _ = 0 := neg_add_cancel _
  have ht' := congrArg (fun z : ZMod M => (h:ZMod M)*z) ht
  simpa only [← mul_assoc, inv_two h hh hM,one_mul,mul_zero] using ht'

theorem special_top {Q : Type*} [Field Q] [Fintype Q]
    (h : ℕ) (hh : 3 ≤ h) (hM : M=2*h-1) (hqchar : ringChar Q ≠ 2)
    (hqcard : Fintype.card Q = 2*h+1) :
    ∃ g : Q → ZMod M, g 0 = -2 ∧ (∀ x, g x ≠ 1) ∧
      (∑ x, g x) = 0 ∧ (∀ x y, g x=g y ↔ x=y ∨ x= -y) := by
  classical
  obtain ⟨C,hCc,hC1,hC2,hCs⟩ := omitted h hh hM
  let S := Cᶜ
  have hSc : S.card = h+1 := by
    rw [show S=Cᶜ from rfl,card_compl,ZMod.card,hCc]
    omega
  have hSneg : (-2:ZMod M) ∈ S := by simp [S,hC2]
  have hS1 : (1:ZMod M) ∉ S := by simp [S,hC1]
  have hSs : ∑ x∈S,x = (-1:ZMod M) := by
    have he := sum_compl_add_sum C id
    change (∑ x∈S,x) + (∑ x∈C,x) = (∑ x : ZMod M,x) at he
    rw [hCs,sum_mod_zero h hh hM] at he
    exact eq_neg_of_add_eq_zero_left he
  obtain ⟨H,hH⟩ := CyclePilotNonsquare.chooseHalf (K := Q) hqchar
  let f := equiv H hH
  have hc : Fintype.card (Option (Pos H)) = Fintype.card ↥S := by
    rw [Fintype.card_option,Fintype.card_coe,hSc]
    have hc' := card_axis H hH
    omega
  let e0 : Option (Pos H) ≃ ↥S := Fintype.equivOfCardEq hc
  let e := e0.trans (Equiv.swap (e0 none) ⟨(-2:ZMod M),hSneg⟩)
  let t := fun u : Option (Pos H) => (e u).val
  let g := fun x : Q => t (forget (f.symm x))
  have ht0 : t none = -2 := by simp [t,e,Equiv.swap_apply_left]
  have hz : f.symm 0 = none := by
    apply f.injective
    rw [f.apply_symm_apply]
    rfl
  have hmem (x : Q) : g x ∈ S := (e (forget (f.symm x))).property
  refine ⟨g,by simp [g,hz,forget,ht0],fun x hx => hS1 (hx ▸ hmem x),?_,?_⟩
  · have hts : ∑ u,t u = -1 := by
      calc
        _ = ∑ x : ↥S,x.val := Equiv.sum_comp e Subtype.val
        _ = ∑ x∈S,x := by exact Finset.sum_attach S id
        _ = -1 := hSs
    have hpair : ∑ i : Pos H,t (some i) = 1 := by
      rw [Fintype.sum_option,ht0] at hts
      linear_combination hts
    calc
      _ = ∑ u : Option (Bool × Pos H),t (forget u) := Equiv.sum_comp f.symm _
      _ = 0 := by
        rw [Fintype.sum_option,Fintype.sum_prod_type]
        simp [forget,ht0,hpair]
  · intro x y
    change (e (forget (f.symm x))).val = (e (forget (f.symm y))).val ↔ _
    rw [Subtype.val_inj,e.injective.eq_iff,forget_eq,← equiv_neg H hH y]
    exact or_congr f.symm.injective.eq_iff f.symm.injective.eq_iff

#print axioms inv_two
#print axioms cancel_neg_two
#print axioms sum_mod_zero
#print axioms special_top
end CyclePilotTernary
