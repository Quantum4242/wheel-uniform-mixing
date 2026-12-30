import WheelOddConstruct
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import CyclePilotCharacterWindow

noncomputable section
namespace WheelLabelLaw
open Set Finset AddChar MeasureTheory WheelPhaseLaw WheelMeasureLaw CyclePilotCharacterWindow CyclePilotPhaseCriterion
open WheelOddReference
variable {n : ℕ} [NeZero n]
variable {F : Type} [Fintype F] [DecidableEq F] [AddCommGroup F]

/-- The integer coefficient of the hub frequency q in the spectral
list. Independence of q from the real cyclotomic field forces every
spectral relation to preserve this tag. -/
def qtag : I n → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr k) => if k=0 then -1 else 0

def sign : Bool → Circle := fun b=>if b then Circle.exp (Real.pi/2) else -(Circle.exp (Real.pi/2))

theorem sign_coe (b:Bool) : (sign b:ℂ) = if b then Complex.I else -Complex.I := by
  cases b <;> simp [sign,Circle.coe_exp,Complex.exp_pi_div_two_mul_I]

theorem sign_inv_coe (b:Bool) : ((sign b)⁻¹:Circle).val = if b then -Complex.I else Complex.I := by
  rw [show ((sign b)⁻¹:Circle).val = starRingEnd ℂ (sign b:ℂ) from Circle.coe_inv_eq_conj _]
  rw [sign_coe]; cases b <;> simp

private theorem char_sum {A : Type*} [AddCommGroup A]
    (χ : AddChar A Circle) {J : Type*} (s : Finset J) (f:J→A) :
    χ (∑ j∈s,f j)=∏ j∈s,χ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert j s hj ih=>simp [hj,ih,map_add_eq_mul]

def atom (g : I n→F) (ψ : AddChar F ℂ) (b:Bool) : I n→Circle :=
  fun i=>sign b ^ qtag i * (AddChar.circleEquivComplex.symm ψ) (g i)

omit [DecidableEq F] in
theorem atom_legal (g : I n→F) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n)))
    (ψ : AddChar F ℂ) (b:Bool) : legal frequencies (atom g ψ b) := by
  intro w hw
  have hq' := hq w hw
  have hg' := hg w hw
  simp only [tag] at hq' hg'
  simp only [atom,mul_zpow,prod_mul_distrib,← zpow_mul]
  have hprod (S:Finset (I n)) : ∏ x∈S,sign b ^ (qtag x*w x) =
      sign b ^ (∑ x∈S,qtag x*w x) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp
    | insert x S hx ih=>simp [hx,ih,zpow_add]
  rw [hprod]
  have hsum : ∑ i,w i * qtag i=0 := hq'
  have hsum' : ∑ i,qtag i * w i=0 := by simpa [mul_comm] using hsum
  rw [hsum',zpow_zero,one_mul]
  simp_rw [← AddChar.map_zsmul_eq_zpow]
  rw [← char_sum,hg']
  simp

omit [DecidableEq F] in
theorem char_coe (ψ : AddChar F ℂ) (a:F) :
    ((AddChar.circleEquivComplex.symm ψ) a:ℂ)=ψ a := rfl

def legalAtom (g:I n→F) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n)))
    (hg0 : g (.inl ())=0) (ψ : AddChar F ℂ) (b:Bool) : ClockPhase n :=
  ⟨atom g ψ b,atom_legal g hg hq ψ b,by
    change (atom g ψ b (.inl ()):ℂ).re=0
    simp [atom,qtag,hg0,sign_coe]
    cases b <;> simp⟩

omit [NeZero n] [DecidableEq F] in
theorem atom_nonzero (g:I n→F) (ψ : AddChar F ℂ) (b:Bool) (i:ZMod n) (hi:i≠0) :
    coefficients (atom g ψ b) i=ψ (g (r i)) := by
  simp [coefficients,atom,qtag,hi,char_coe,r]

omit [NeZero n] [DecidableEq F] in
theorem atom_zero_flip (g:I n→F) (ψ : AddChar F ℂ) :
    coefficients (atom g ψ false) 0= -coefficients (atom g ψ true) 0 := by
  simp only [coefficients,ite_true,atom,qtag,zpow_one,zpow_neg_one,Circle.coe_mul,char_coe,
    sign_coe,sign_inv_coe,Bool.false_eq_true,ite_false,ite_true]
  ring

omit [NeZero n] [DecidableEq F] in
theorem atom_pair (g:I n→F) (ψ : AddChar F ℂ) (b:Bool)
    (i j:ZMod n) (hi:i≠0) (hj:j≠0) :
    coefficients (atom g ψ b) i*starRingEnd ℂ (coefficients (atom g ψ b) j)=ψ (g (r i)-g (r j)) := by
  rw [atom_nonzero _ _ _ _ hi,atom_nonzero _ _ _ _ hj]
  have h := Circle.coe_inv_eq_conj ((AddChar.circleEquivComplex.symm ψ) (g (r j)))
  rw [Circle.coe_inv,char_coe] at h
  rw [← h,sub_eq_add_neg,map_add_eq_mul,map_neg_eq_inv]

abbrev Nontriv (F:Type) [AddCommGroup F] := {ψ : AddChar F ℂ // ψ≠0}
noncomputable instance : Fintype (Nontriv F) := by classical exact Fintype.ofFinite _

omit [DecidableEq F] in
theorem nontriv_card : Fintype.card (Nontriv F)+1=Fintype.card F := by
  classical
  have he : Fintype.card {ψ : AddChar F ℂ // ψ=0}=1 := by simp
  change Fintype.card {ψ : AddChar F ℂ // ψ≠0}+1=Fintype.card F
  rw [Fintype.card_subtype_compl (fun ψ : AddChar F ℂ=>ψ=0),he,AddChar.card_eq]
  have hp : 0 < Fintype.card F := Fintype.card_pos
  omega

theorem nontriv_sum (a:F) (ha:a≠0) : ∑ ψ:Nontriv F,ψ.val a = -1 := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun ψ : AddChar F ℂ=>ψ=0)
    (fun ψ=>ψ a)
  rw [AddChar.sum_apply_eq_ite,ite_eq_right ha] at h
  have hz (ψ : {ψ:AddChar F ℂ // ψ=0}) : ψ.val a=1 := by rw [ψ.property]; simp
  simp_rw [hz] at h
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  simp at h
  have he := eq_neg_of_add_eq_zero_right h
  convert he using 1
  congr 1
  ext ψ; simp

set_option backward.isDefEq.respectTransparency false in
/-- Complete positive probability law on odd nonsmall wheels from
a separating sound finite-group spectral label and independent clock
tag. The finite group budget must be strictly below n-2. -/
theorem odd_wheel_from_labels_with_reference (hodd : Odd n) (hn:3≤n)
    (href0 : (∫ z,readout z ∂(WheelHaar.reference (n:=n)))=1) (B:ℝ) (hB:0≤B)
    (g:I n→F) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n)))
    (hg0:g (.inl ())=0)
    (hsep : ∀ i j : ZMod n, i≠0 → j≠0 → i≠j → i≠-j → g (r i)≠g (r j))
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<n-2) :
    ∃ (K : Type) (_ : Fintype K) (t w:K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  classical
  let J := Nontriv F × Bool
  let m : ℝ := Fintype.card (Nontriv F)
  have hmpos : 0<m := by
    have hh := nontriv_card (F:=F)
    have h : 0<Fintype.card (Nontriv F) := by omega
    dsimp [m]
    exact_mod_cast h
  let w : J→ℝ := fun _=>1/(2*m)
  let z : J→ClockPhase n := fun k=>legalAtom g hg hq hg0 k.1.val k.2
  have hw : ∀ k,0≤w k := fun _=>by dsimp [w]; positivity
  have hm1 : ∑ k,w k=1 := by
    simp only [sum_const,card_univ,J,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,w]
    change m*2*(1/(2*m))=1
    field_simp
  let c : ℂ := -1/(m:ℂ)
  let δ : ℝ := ((n:ℝ)-3)/m-1
  have hd : 0<δ := by
    have hn' : Fintype.card (Nontriv F) + 3 < n := by
      have hh := nontriv_card (F:=F)
      omega
    have hnr : (m:ℝ)+3<n := by dsimp [m]; exact_mod_cast hn'
    dsimp [δ]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hmpos).mpr
    linarith
  apply WheelOddConstruct.negative_margin_from_reference hn href0 B hB z w hw hm1 δ hd
  funext d
  have hzero₁ (j:ZMod n) (hj:j≠0) :
      ∑ k,(w k:ℂ)*coefficients (z k).val 0*starRingEnd ℂ (coefficients (z k).val j)=0 := by
    simp only [J,Fintype.sum_prod_type,w,z,legalAtom]
    apply sum_eq_zero
    intro ψ _
    simp only [Fintype.sum_bool,atom_nonzero _ _ _ j hj]
    rw [atom_zero_flip]
    ring
  have hzero₂ (j:ZMod n) (hj:j≠0) :
      ∑ k,(w k:ℂ)*coefficients (z k).val j*starRingEnd ℂ (coefficients (z k).val 0)=0 := by
    have h := congrArg (starRingEnd ℂ) (hzero₁ j hj)
    simp only [map_sum,map_mul,map_zero,Complex.conj_ofReal,Complex.conj_conj] at h
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have href (j:ZMod n) (hj:j≠0) :
      ∑ k,(w k:ℂ)*coefficients (z k).val (-j)*starRingEnd ℂ (coefficients (z k).val j)=1 := by
    have he (k:J) : coefficients (z k).val (-j)*starRingEnd ℂ (coefficients (z k).val j)=1 := by
      rw [WheelLagRank.coefficients_reflection _ (z k).property.1 j]
      simp [coefficients,hj,Complex.mul_conj,Circle.normSq_coe]
    simp_rw [mul_assoc,he,mul_one]
    exact_mod_cast hm1
  have hother (i j:ZMod n) (hi:i≠0) (hj:j≠0) (hij:i≠j) (hij':i≠-j) :
      ∑ k,(w k:ℂ)*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)=c := by
    have hdif := sub_ne_zero.mpr (hsep i j hi hj hij hij')
    simp only [J,Fintype.sum_prod_type,w,z,legalAtom,mul_assoc,atom_pair _ _ _ _ _ hi hj,
      Fintype.sum_bool,← two_mul]
    rw [← mul_sum,← mul_sum]
    have he := nontriv_sum (g (r i)-g (r j)) hdif
    rw [he]
    simp [c]
    ring
  have hh := WheelOddConstruct.odd_pair_negative hodd z w c hzero₁ hzero₂ href hother d
  rw [hh]
  simp only [Pi.neg_apply,Pi.smul_apply,Pi.one_apply,Complex.real_smul,mul_one]
  change 1+((n:ℂ)-3)*c=-(δ:ℂ)
  simp [c,δ]
  ring

theorem odd_wheel_from_labels (hodd : Odd n) (hn:9≤n) (B:ℝ) (hB:0≤B)
    (g:I n→F) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n)))
    (hg0:g (.inl ())=0)
    (hsep : ∀ i j : ZMod n, i≠0 → j≠0 → i≠j → i≠-j → g (r i)≠g (r j))
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<n-2) :
    ∃ (K : Type) (_ : Fintype K) (t w:K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ) :=
  odd_wheel_from_labels_with_reference hodd (by omega) (WheelOddReference.reference_lags hodd hn) B hB
    g hg hq hg0 hsep hm hmn

#print axioms atom_legal
#print axioms atom_pair
#print axioms atom_zero_flip
#print axioms nontriv_sum
#print axioms odd_wheel_from_labels_with_reference
#print axioms odd_wheel_from_labels
end WheelLabelLaw

