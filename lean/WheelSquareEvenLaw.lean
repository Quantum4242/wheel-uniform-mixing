import WheelSquareGrid
import WheelSquareEvenTag

noncomputable section
namespace WheelSquareEvenLaw
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelSquareTag WheelSquareAtom
open WheelSquareGrid WheelSquareCompensate WheelOddFamilies WheelLabelLaw WheelMatchedKernel
open CyclePilotCharacterWindow CyclePilotCorrelation WheelRationalKernel
variable {n:ℕ} [NeZero n] {F:Type} [AddCommGroup F]

/-- A generic conditional shifted-grid measure. The grid's matched
moment parameter is τ (zero for uniform, rho for interpolated). The
character and hub-sign weights are separated exactly. -/
theorem finite_grid_law {A:Type} [Fintype A] {s:ℕ} [NeZero s]
    (hn:1<n) (hs:q n=(s:ℝ))
    (f:ZMod n→F) (a:F) (ha:(2:ℤ) • a=f 0)
    (hd:Function.Injective (fun x:F=>(2:ℤ) • x)) (hf:sound lam f)
    (χ:A→AddChar F Circle) (p:A→ℝ) (hp:∀ x,0≤p x) (hp1:∑ x,p x=1)
    (τ:ℝ) (W:A→Bool→ZMod s→ℝ)
    (hW:∀ x b j,0≤W x b j) (hW1:∀ x b,∑ j,W x b j=1)
    (hM:∀ x b (k:ℤ),|k|≤3→
      ∑ j:ZMod s,(W x b j:ℂ)*(shiftedGrid (χ x a) b j:ℂ)^k=if k=0 then 1 else (τ:ℂ)) :
    ∃ (z:A×Bool×ZMod s→ClockPhase n) (w:A×Bool×ZMod s→ℝ),
      (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
      (∀ j,j≠0→finiteMoment z w 0 j=0) ∧
      (∀ j,j≠0→finiteMoment z w (-j) j=1) ∧
      ∀ i j,i≠0→j≠0→finiteMoment z w i j =
        (∑ x:A,(p x:ℂ)*(χ x (f i-f j):ℂ))*
          (if dLabel i=dLabel j then 1 else (τ:ℂ)) := by
  classical
  let J := A×Bool×ZMod s
  let z : J→ClockPhase n := fun k=>
    ⟨squareAtom f a s (χ k.1) (shiftedGrid (χ k.1 a) k.2.1 k.2.2),
      WheelSquareAtom.atom_legal _ _ _ _ (squareTag_sound f a s (by exact_mod_cast hs) ha hd hf)
        (WheelSquareEvenTag.square_integer hn s (by exact_mod_cast hs)),
      squareAtom_clock f a s (χ k.1) _ (shiftedGrid_clock _ _ _)⟩
  let w : J→ℝ := fun k=>p k.1/2*W k.1 k.2.1 k.2.2
  have hw : ∀ k,0≤w k := fun k=>mul_nonneg (div_nonneg (hp _) (by norm_num)) (hW _ _ _)
  have hw1 : ∑ j,w j=1 := by
    simp only [J,w,Fintype.sum_prod_type,← mul_sum,hW1,mul_one,Fintype.sum_bool,← add_div,
      ← two_mul,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),hp1]
  have h0 (j:ZMod n) (hj:j≠0) : finiteMoment z w 0 j=0 := by
    unfold finiteMoment
    have he (k:J) : (w k:ℂ)*coefficients (z k).val 0*starRingEnd ℂ (coefficients (z k).val j)=
      ((p k.1:ℂ)/2*((sign k.2.1:ℂ)/(s:ℂ)*(χ k.1 (a-f j):ℂ)))*
        ((W k.1 k.2.1 k.2.2:ℂ)*(shiftedGrid (χ k.1 a) k.2.1 k.2.2:ℂ)^(1-dLabel j)) := by
      rw [mul_assoc]
      change _=_
      rw [show (z k).val=squareAtom f a s (χ k.1) (shiftedGrid (χ k.1 a) k.2.1 k.2.2) from rfl,
        zero_pair f a s hs _ _ _ (shiftedGrid_sign _ _ _) _ hj]
      simp [w]
      ring
    simp_rw [he]
    simp only [J,Fintype.sum_prod_type,← mul_sum]
    have hk:|1-dLabel j|≤3 := by rw [abs_sub_comm]; exact WheelSquareEvenTag.d_one_gap j
    simp_rw [hM _ _ _ hk]
    apply sum_eq_zero
    intro x _
    rw [Fintype.sum_bool]
    simp [sign_coe]
    split_ifs <;> ring
  have hr (j:ZMod n) (hj:j≠0) : finiteMoment z w (-j) j=1 := by
    have hh (k:J) : coefficients (z k).val (-j)*starRingEnd ℂ (coefficients (z k).val j)=1 := by
      rw [WheelLagRank.coefficients_reflection _ (z k).property.1 j]
      simp [coefficients,hj,Complex.mul_conj,Circle.normSq_coe]
    unfold finiteMoment
    simp_rw [mul_assoc,hh,mul_one]
    exact_mod_cast hw1
  refine ⟨z,w,hw,hw1,h0,hr,?_⟩
  intro i j hi hj
  unfold finiteMoment
  have he (k:J) : (w k:ℂ)*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)=
      ((p k.1:ℂ)/2*(χ k.1 (f i-f j):ℂ))*
      ((W k.1 k.2.1 k.2.2:ℂ)*(shiftedGrid (χ k.1 a) k.2.1 k.2.2:ℂ)^(dLabel i-dLabel j)) := by
    rw [mul_assoc]
    rw [show (z k).val=squareAtom f a s (χ k.1) (shiftedGrid (χ k.1 a) k.2.1 k.2.2) from rfl,
      nonzero_pair _ _ _ _ _ _ _ hi hj]
    simp [w]
    ring
  simp_rw [he]
  simp only [J,Fintype.sum_prod_type,← mul_sum]
  have hk:|dLabel i-dLabel j|≤3 := WheelSquareEvenTag.d_gap_bound i j hi hj
  simp_rw [hM _ _ _ hk,sub_eq_zero]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  ring


#print axioms finite_grid_law
end WheelSquareEvenLaw
