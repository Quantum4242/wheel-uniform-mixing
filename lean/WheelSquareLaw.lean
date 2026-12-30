import WheelSquareGrid

noncomputable section
namespace WheelSquareLaw
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelSquareTag WheelSquareAtom
open WheelSquareGrid WheelSquareCompensate WheelOddFamilies WheelLabelLaw WheelMatchedKernel
open CyclePilotCharacterWindow CyclePilotCorrelation WheelRationalKernel
variable {n:ℕ} [NeZero n] {F:Type} [AddCommGroup F]

/-- A generic conditional shifted-grid measure. The grid's matched
moment parameter is τ (zero for uniform, rho for interpolated). The
character and hub-sign weights are separated exactly. -/
theorem finite_grid_law {A:Type} [Fintype A] {s:ℕ} [NeZero s]
    (ho:Odd n) (hn:1<n) (hs:q n=(s:ℝ))
    (f:ZMod n→F) (a:F) (ha:(2:ℤ) • a=f 0)
    (hd:Function.Injective (fun x:F=>(2:ℤ) • x)) (hf:sound lam f)
    (χ:A→AddChar F Circle) (p:A→ℝ) (hp:∀ x,0≤p x) (hp1:∑ x,p x=1)
    (τ:ℝ) (W:A→Bool→ZMod s→ℝ)
    (hW:∀ x b j,0≤W x b j) (hW1:∀ x b,∑ j,W x b j=1)
    (hM:∀ x b (k:ℤ),|k|≤2→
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
    legalSquareAtom ho hn f a s (by exact_mod_cast hs) ha hd hf (χ k.1)
      (shiftedGrid (χ k.1 a) k.2.1 k.2.2) (shiftedGrid_clock _ _ _)
  let w : J→ℝ := fun k=>p k.1/2*W k.1 k.2.1 k.2.2
  have hw : ∀ k,0≤w k := fun k=>mul_nonneg (div_nonneg (hp _) (by norm_num)) (hW _ _ _)
  have hw1 : ∑ j,w j=1 := by
    simp only [J,w,Fintype.sum_prod_type,← mul_sum,hW1,mul_one,Fintype.sum_bool,← add_div,
      ← two_mul,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),hp1]
  have hbound (i:ZMod n) (hi:i≠0) : -1≤dLabel i∧dLabel i≤1 := abs_le.mp (dLabel_bound ho i hi)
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
    have hk:|1-dLabel j|≤2 := by have := hbound j hj; apply abs_le.mpr; omega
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
  have hk:|dLabel i-dLabel j|≤2 := by
    have := hbound i hi; have := hbound j hj; apply abs_le.mpr; omega
  simp_rw [hM _ _ _ hk,sub_eq_zero]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  ring

/-- End-to-end square-clock existence for any sound, separating,
sufficiently small odd-order cycle label. No interpolation premise
remains: the rational kernel supplies the actual grid weights. -/
theorem square_from_labels {s l:ℕ} [NeZero s] [Fintype F] [DecidableEq F]
    (ho:Odd n) (hn:9≤n) (he:s=2*l+2) (hl:5≤l) (hs:q n=(s:ℝ))
    (f:ZMod n→F) (hf:sound lam f) (hoF:Odd (Fintype.card F))
    (hsep:∀ i j:ZMod n,i≠0→j≠0→i≠j→i≠ -j→f i≠f j)
    (hm:1<Fintype.card F) (hbudget:(Fintype.card F:ℝ)<((n:ℝ)-2)*rho l)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  obtain ⟨a,ha⟩ := WheelCycleLift.odd_card_half hoF (f 0)
  let m : ℝ := Fintype.card (Nontriv F)
  have hmpos : 0<m := by
    have hh := nontriv_card (F:=F)
    have h : 0<Fintype.card (Nontriv F) := by omega
    dsimp [m]; exact_mod_cast h
  have hmcard : m+1=(Fintype.card F:ℝ) := by
    dsimp [m]; exact_mod_cast nontriv_card (F:=F)
  have hbud : m+1<((n:ℝ)-2)*rho l := hmcard ▸ hbudget
  let χ : Nontriv F→AddChar F Circle := fun x=>AddChar.circleEquivComplex.symm x.val
  let p : Nontriv F→ℝ := fun _=>1/m
  let W : Nontriv F→Bool→ZMod s→ℝ := fun x b j=>weight (l:=l) ((χ x a)⁻¹*rootSign s b) j
  have hp0 : ∀ x,0≤p x := fun _=>div_nonneg zero_le_one hmpos.le
  have hp1 : ∑ x,p x=1 := by
    simp only [p,sum_const,card_univ,nsmul_eq_mul]; change m*(1/m)=1
    field_simp
  obtain ⟨z,w,hw,hw1,hz0,hzr,hzm⟩ := finite_grid_law ho (by omega) hs f a ha
    (WheelCycleLift.odd_card_double hoF) hf χ p hp0 hp1 (rho l) W
    (fun x b j=>weight_nonneg hl _ j) (fun x b=>weights_mass he hl _)
    (fun x b k hk=>shifted_matched_moment he hl (χ x a) b k hk)
  let χ0 : Unit→AddChar F Circle := fun _=>0
  let p0 : Unit→ℝ := fun _=>1
  let W0 : Unit→Bool→ZMod s→ℝ := fun _ _ _=>1/(s:ℝ)
  have hspos : (0:ℝ)<s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hW01 (x:Unit) (b:Bool) : ∑ j:ZMod s,W0 x b j=1 := by
    simp only [W0,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
  obtain ⟨u,v,hv,hv1,hu0,hur,hum⟩ := finite_grid_law ho (by omega) hs f a ha
    (WheelCycleLift.odd_card_double hoF) hf χ0 p0 (by simp [p0]) (by simp [p0]) 0 W0
    (fun _ _ _=>div_nonneg zero_le_one hspos.le) hW01
    (fun x b k hk=>by simpa [W0,Complex.ofReal_div] using shifted_uniform_moment (s:=s) (by omega) (χ0 x a) b k hk)
  have hpos : 0<rho l := by
    have hh := WheelRationalKernel.budget (s:=s) (l:=l) (by omega) he
    exact hh.1
  have hle : rho l≤1 := (WheelRationalKernel.budget (s:=s) (l:=l) (by omega) he).2.1
  apply compensate ho hn B hB m (rho l) hmpos hpos hle hbud (dLabel (n:=n))
    z u w v hw hv hw1 hv1 hz0 hu0 hzr hur
  · intro i j hi hj hij hij'
    rw [hzm i j hi hj]
    have hdif := sub_ne_zero.mpr (hsep i j hi hj hij hij')
    have hc : ∑ x:Nontriv F,(p x:ℂ)*(χ x (f i-f j):ℂ)= -(1/(m:ℂ)) := by
      simp only [p,χ,Complex.ofReal_div,Complex.ofReal_one,char_coe,← mul_sum]
      rw [nontriv_sum _ hdif]
      ring
    rw [hc]
    by_cases h:dLabel i=dLabel j <;> simp [h] <;> ring
  · intro i j hi hj _ _
    rw [hum i j hi hj]
    simp [χ0,p0]

#print axioms finite_grid_law
#print axioms square_from_labels
end WheelSquareLaw
