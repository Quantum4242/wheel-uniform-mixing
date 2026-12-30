import CyclePilotSignedResidueSine
import CyclePilotFourfoldSectorUAM
import CyclePilotCorrelatedMassMargin
import CyclePilotFullAntisymTuple

/-! General physical fourfold readout from independent signed sector
labels with strict cardinality bounds and ordinary root prime fibres. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotFourfoldSectorUAM
open Finset CyclePilotProductCharacters CyclePilotRadical CyclePilotCorrelatedCategories AddChar CyclePilotCharacterWindow

theorem fibre_four_reindex_general {m p : ℕ} [NeZero m]
    (hp : Nat.Prime p) (hd : p∣m) (ho : Odd m)
    {B : Type*} [AddCommMonoid B] (F : ZMod m→B) (c : ZMod m) :
    ∑ l : Fin p,F (c+((4*(m/p)*l.val:ℕ):ZMod m)) =
      ∑ l : Fin p,F (c+(l:ℕ) • ((m/p:ℕ):ZMod m)) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let q := m/p
  have hm : q*p=m := Nat.div_mul_cancel hd
  have hp3 : 3≤p := by
    have h := hp.two_le
    obtain ⟨k,hk⟩ := odd_of_dvd_odd hd ho
    omega
  have hf : (4:ZMod p)≠0 := by
    intro he
    have h := (ZMod.natCast_eq_zero_iff 4 p).mp (by exact_mod_cast he)
    have := Nat.le_of_dvd (by decide : 0<4) h
    have hpodd := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := hpodd
    have : p=3 := by omega
    rw [this] at h
    omega
  let E : ZMod p ≃ ZMod p := Equiv.ofBijective (fun z => (4:ZMod p)*z)
    ⟨fun a b he => mul_left_cancel₀ hf he,
     Finite.injective_iff_surjective.mp (fun a b he => mul_left_cancel₀ hf he)⟩
  let e : Fin p ≃ Fin p := (CyclePilotAxis.finResidue p).trans (E.trans (CyclePilotAxis.finResidue p).symm)
  have he (l : Fin p) : (e l).val=(4*l.val)%p := by
    have heq : CyclePilotAxis.finResidue p (e l)=4*(CyclePilotAxis.finResidue p l) := by
      simp [e,E]
      rfl
    rw [CyclePilotAxis.finResidue_apply,CyclePilotAxis.finResidue_apply] at heq
    have hh := congrArg ZMod.val heq
    change (((e l).val:ℕ):ZMod p).val=(((4:ℕ):ZMod p)*(l.val:ZMod p)).val at hh
    rw [ZMod.val_natCast_of_lt (e l).isLt,← Nat.cast_mul,ZMod.val_natCast] at hh
    exact hh
  apply Fintype.sum_equiv e
  intro l
  apply congrArg (fun x : ZMod m=>F (c+x))
  rw [nsmul_eq_mul,he]
  change ((4*q*l.val:ℕ):ZMod m)=(((4*l.val)%p:ℕ):ZMod m)*(q:ZMod m)
  rw [← Nat.cast_mul]
  have hh := Nat.mod_add_div (4*l.val) p
  have hprod : 4*q*l.val=((4*l.val)%p)*q+m*((4*l.val)/p) := by
    calc
      _ = q*(4*l.val) := by ring
      _ = q*((4*l.val)%p+p*((4*l.val)/p)) := congrArg (fun z => q*z) hh.symm
      _ = _ := by rw [← hm]; ring
  rw [hprod,Nat.cast_add,Nat.cast_mul m,ZMod.natCast_self,zero_mul,add_zero]

/-- The symmetric character table and positive-mass requirements are
automatic from the group size bounds. -/
theorem finiteUniform_fourfold_sizes {m : ℕ} [NeZero m] [NeZero (4*m)]
    (hm : 3≤m) (ho : Odd m)
    {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]
    (hGc : 1<Fintype.card G) (hHc : 1<Fintype.card H)
    (hGm : Fintype.card G<2*m-1) (hHm : Fintype.card H<2*m-1)
    (χ : G→AddChar G Circle) (ψ : H→AddChar H Circle)
    (hχs : ∀ a x,χ a x=χ x a) (hψs : ∀ a x,ψ a x=ψ x a)
    (hχp : ∀x:G,x≠0 → ∃ a,χ a x≠1)
    (hψp : ∀x:H,x≠0 → ∃ a,ψ a x≠1)
    (F : ZMod m→G) (S : ZMod m→H)
    (hFr : ∀ c,F (-c)=F c) (hSr : ∀ c,S (-c)=-S c)
    (hF0 : ∀ c,F c≠0) (hS0 : ∀ c,S c=0 ↔ c=0)
    (hFi : ∀ c d : ZMod m,∀ a b : ℤ,(a=1 ∨ a=-1) → (b=1 ∨ b=-1) →
        a • F c=b • F d → a=b ∧ (c=d ∨ c=-d))
    (hSi : Function.Injective S)
    (hFf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ c : ZMod m,
      ∑ l : Fin p,F (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0)
    (hSf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ c : ZMod m,
      ∑ l : Fin p,S (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0) :
    residueLaw (4*m) := by
  classical
  let I := {x : G // x≠0}
  let J := {x : H // x≠0}
  have hIc : Fintype.card I+1=Fintype.card G := by
    have hpos : 0<Fintype.card G := by omega
    simp [I,Fintype.card_subtype_compl]
    omega
  have hJc : Fintype.card J+1=Fintype.card H := by
    have hpos : 0<Fintype.card H := by omega
    simp [J,Fintype.card_subtype_compl]
    omega
  have hI : 0<Fintype.card I := by omega
  have hJ : 0<Fintype.card J := by omega
  have hL : 2<(2*m:ℝ) := by exact_mod_cast (by omega : 2<2*m)
  have hEG : 1<(Fintype.card G:ℝ) := by exact_mod_cast hGc
  have hEH : 1<(Fintype.card H:ℝ) := by exact_mod_cast hHc
  have hLG : (Fintype.card G:ℝ)<2*(m:ℝ)-1 := by
    have h : Fintype.card G+1<2*m := by omega
    have h' : (Fintype.card G:ℝ)+1<2*(m:ℝ) := by exact_mod_cast h
    linarith
  have hLH : (Fintype.card H:ℝ)<2*(m:ℝ)-1 := by
    have h : Fintype.card H+1<2*m := by omega
    have h' : (Fintype.card H:ℝ)+1<2*(m:ℝ) := by exact_mod_cast h
    linarith
  have hpos (s t : Bool) :
      0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1)
      (CyclePilotCorrelatedCycle.within (2*m)) (CyclePilotCorrelatedCycle.cross (2*m)) s t := by
    have hi := congrArg (fun n : ℕ => (n:ℝ)) hIc
    have hj := congrArg (fun n : ℕ => (n:ℝ)) hJc
    rw [Nat.cast_add,Nat.cast_one] at hi hj
    rw [hi,hj]
    change 0<mass (Fintype.card G:ℝ) (Fintype.card H:ℝ)
      (-1/((2*m:ℕ)-1:ℝ)) (2/(((2*m:ℕ)-1:ℝ)*((2*m:ℕ)-2:ℝ))) s t
    push_cast
    exact parity_mass_margin (2*m) _ _ hL hEG hEH hLG hLH s t
  exact finiteUniform_fourfold_sector hm ho hI hJ
    (fun x : I=>χ x.1) (fun x : J=>ψ x.1)
    (nonzero_sum χ hχs hχp) (nonzero_sum ψ hψs hψp)
    F S hFr hSr hF0 hS0 hFi hSi
    (fun p hp hd c=>by rw [fibre_four_reindex_general hp hd ho]; exact hFf p hp hd c)
    (fun p hp hd c=>by rw [fibre_four_reindex_general hp hd ho]; exact hSf p hp hd c)
    hpos

#print axioms fibre_four_reindex_general
#print axioms finiteUniform_fourfold_sizes
end CyclePilotFourfoldSectorUAM

