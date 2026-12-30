import WheelPuncturedExcessRows

/-! Uniform negative margin lift through arbitrary odd excess ≥7.
The exact same central law is retained in both pool mixtures. -/
noncomputable section
namespace WheelPuncturedExcess
open scoped BigOperators
open Finset CyclePilotResidueBlock CyclePilotExcessGeometry CyclePilotCoreFiniteRetarget CyclePilotCoreRowLaw CyclePilotExcessPool
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {δ : ℝ}

theorem excess_punctured_general (hoM : Odd M) (hoN : Odd N) (hN : 1<N) (hsq : Squarefree N)
    (hcover : ∀ p : ℕ,p.Prime→p∣M*N→p∣N) (hM7 : 7≤M)
    (hδ : 0≤δ) (hδ2 : δ≤1/2) {I:Type} [Fintype I] (A:WheelPuncturedLaw.Law N I δ) :
    ∃ (J:Type) (_:Fintype J),Nonempty (WheelPuncturedLaw.Law (M*N) J δ) := by
  classical
  obtain ⟨b,hM⟩ := hoM
  have hb : 3≤b := by omega
  have hb0 : 0<b := by omega
  let R := if Odd b then b else b+1
  have hR : 1<R := by dsimp [R]; split_ifs <;> omega
  let : NeZero R := ⟨by omega⟩
  have hRb : b≤R := by dsimp [R]; split_ifs <;> omega
  have hRb' : R≤b+1 := by dsimp [R]; split_ifs <;> omega
  have hoR : Odd R := by
    dsimp [R]
    split_ifs with he
    · exact he
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp he
      exact ⟨a,by omega⟩
  let tag : Fin b→ZMod R := fun a=>a.val
  have hti : Function.Injective tag := by
    intro x y he
    apply Fin.ext
    have hh := congrArg ZMod.val he
    simpa [tag,ZMod.val_natCast_of_lt (x.isLt.trans_le hRb),ZMod.val_natCast_of_lt (y.isLt.trans_le hRb)] using hh
  obtain ⟨k,⟨P⟩⟩ := markedPool_exists (N:=N) (R:=R) hoN hsq hoR hR tag hti
  obtain ⟨l,⟨H⟩⟩ := rootHaar_exists hoN
  let γ : ℝ := -1/((R:ℝ)-1)
  have hγ : (γ:ℂ)= -1/((R:ℂ)-1) := by simp [γ]
  rw [← hγ] at P
  let P' := translate P
  have Q := sharedPool (B:=Fin b) H
  rw [← Complex.ofReal_one] at Q
  let Q' := translate Q
  let negLong : ℝ := 1+((M:ℝ)-3)*γ
  let posLong : ℝ := 1+((M:ℝ)-3)*1
  have hneg : negLong≤ -1/2 := by
    have hRr : (1:ℝ)<R := by exact_mod_cast hR
    have hMb : (M:ℝ)=2*b+1 := by exact_mod_cast hM
    have hRbr : (R:ℝ)≤b+1 := by exact_mod_cast hRb'
    have hbr : (3:ℝ)≤b := by exact_mod_cast hb
    have hh : (3:ℝ)/2*((R:ℝ)-1)≤(M:ℝ)-3 := by
      by_cases h:b=3
      · subst b
        have he : R=3 := by simp [R,show Odd 3 from ⟨1,rfl⟩]
        rw [he,hMb]
        norm_num
      · have hb4 : (4:ℝ)≤b := by exact_mod_cast (by omega : 4≤b)
        linarith
    dsimp [negLong,γ]
    have he := (le_div_iff₀ (by linarith : 0<(R:ℝ)-1)).mpr hh
    rw [show ((M:ℝ)-3)*(-1/((R:ℝ)-1)) = -(((M:ℝ)-3)/((R:ℝ)-1)) by ring]
    linarith
  have hpos : 0<posLong := by
    dsimp [posLong]
    have hm7 : (7:ℝ)≤M := by exact_mod_cast hM7
    linarith
  let θ := (posLong+δ)/(posLong-negLong)
  have hden : 0<posLong-negLong := by linarith
  have hθ : 0≤θ := div_nonneg (by linarith) hden.le
  have hθ1 : θ≤1 := (div_le_one hden).mpr (by linarith)
  refine ⟨_,inferInstance,⟨{
    weight:=Sum.elim (fun j=>θ*weight A P' j) (fun j=>(1-θ)*weight A Q' j)
    phase:=Sum.elim (phase A P' hb0) (phase A Q' hb0)
    nonneg:=?_
    mass:=?_
    legal:=?_
    reflect:=?_
    difference:=?_
    anomalous:=?_ }⟩⟩
  · rintro (j|j)
    · exact mul_nonneg hθ (weight_nonneg A P' j)
    · exact mul_nonneg (by linarith) (weight_nonneg A Q' j)
  · rw [Fintype.sum_sum_type]
    simp [←mul_sum,weight_mass]
  · rintro (j|j)
    · exact phase_legal A P' hb0 hM hN hoN hcover j
    · exact phase_legal A Q' hb0 hM hN hoN hcover j
  · rintro (j|j) i
    · exact phase_reflect A P' hb0 hM j i
    · exact phase_reflect A Q' hb0 hM j i
  · intro h hh
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,← mul_sum]
    by_cases hz:low h=0
    · obtain ⟨d,rfl⟩ := (low_zero_iff h).mp hz
      have hd : d≠0 := fun he=>hh (by rw [he,embed_zero])
      rw [punctured_short A P' hb0 hM ⟨b,by omega⟩ d hd,punctured_short A Q' hb0 hM ⟨b,by omega⟩ d hd]
      push_cast
      ring
    · rw [punctured_long A P' hb0 hM ⟨b,by omega⟩ hoN h hz,punctured_long A Q' hb0 hM ⟨b,by omega⟩ hoN h hz]
      change (θ:ℂ)*(negLong:ℂ)+((1-θ:ℝ):ℂ)*(posLong:ℂ)=-(δ:ℂ)
      have hreal : θ*negLong+(1-θ)*posLong= -δ := by
        dsimp [θ]; field_simp [hden.ne']; ring
      exact_mod_cast hreal
  · intro h
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,←mul_sum,punctured_anomalous,mul_zero,add_zero]

#print axioms excess_punctured_general
end WheelPuncturedExcess
