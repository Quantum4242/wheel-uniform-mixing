import WheelSquareTag

noncomputable section
namespace WheelSquareCompensate
open scoped BigOperators
open Finset MeasureTheory WheelPhaseLaw WheelMeasureLaw WheelOddFamilies WheelOddConstruct
variable {n:ℕ} [NeZero n]

def finiteMoment {J:Type} [Fintype J] (z:J→ClockPhase n) (w:J→ℝ) (i j:ZMod n) : ℂ :=
  ∑ k,(w k:ℂ)*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)

/-- A normalized convex combination of legal finite laws, with explicit
moment linearity. No positivity or independence assumed here. -/
theorem blend_moment {J K:Type} [Fintype J] [Fintype K]
    (z:J→ClockPhase n) (u:K→ClockPhase n) (w:J→ℝ) (v:K→ℝ) (a b:ℝ)
    (i j:ZMod n) :
    finiteMoment (Sum.elim z u) (Sum.elim (fun k=>b*w k) (fun k=>a*v k)) i j =
    (b:ℂ)*finiteMoment z w i j+(a:ℂ)*finiteMoment u v i j := by
  unfold finiteMoment
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul]
  rw [mul_sum,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring

/-- Matched first and second Fourier moments compensate the distortion
caused by the square clock. The statement only requires the two
resulting finite laws over actual legal phases, then reuses the exact
Haar/interior/Carathéodory realization. -/
theorem compensate {J K:Type} [Fintype J] [Fintype K]
    (ho:Odd n) (hn:9≤n) (B:ℝ) (hB:0≤B)
    (m ρ:ℝ) (hm:0<m) (hρ:0<ρ) (hρ1:ρ≤1)
    (hbudget:m+1<((n:ℝ)-2)*ρ)
    (D:ZMod n→ℤ)
    (z:J→ClockPhase n) (u:K→ClockPhase n) (w:J→ℝ) (v:K→ℝ)
    (hw:∀ k,0≤w k) (hv:∀ k,0≤v k) (hw1:∑ k,w k=1) (hv1:∑ k,v k=1)
    (hz0 : ∀ j,j≠0→finiteMoment z w 0 j=0)
    (hu0 : ∀ j,j≠0→finiteMoment u v 0 j=0)
    (hzr : ∀ j,j≠0→finiteMoment z w (-j) j=1)
    (hur : ∀ j,j≠0→finiteMoment u v (-j) j=1)
    (hzc : ∀ i j,i≠0→j≠0→i≠j→i≠ -j→
      finiteMoment z w i j=if D i=D j then -(1/(m:ℂ)) else -(ρ:ℂ)/(m:ℂ))
    (huc : ∀ i j,i≠0→j≠0→i≠j→i≠ -j→
      finiteMoment u v i j=if D i=D j then 1 else 0) :
    lateLaw n B := by
  classical
  let den := m+1-ρ
  have hd : 0<den := by dsimp [den]; linarith
  let a := (1-ρ)/den
  let b := m/den
  have ha : 0≤a := div_nonneg (by linarith) hd.le
  have hb : 0≤b := div_nonneg hm.le hd.le
  have hab : b+a=1 := by
    dsimp only [a,b]
    rw [← add_div]
    have he : m+(1-ρ)=den := by dsimp [den]; ring
    rw [he,div_self hd.ne']
  let zz : J⊕K→ClockPhase n := Sum.elim z u
  let ww : J⊕K→ℝ := Sum.elim (fun k=>b*w k) (fun k=>a*v k)
  have hww : ∀ k,0≤ww k := by rintro (k|k); exact mul_nonneg hb (hw k); exact mul_nonneg ha (hv k)
  have hww1 : ∑ k,ww k=1 := by
    rw [Fintype.sum_sum_type]
    simp only [ww,Sum.elim_inl,Sum.elim_inr,← mul_sum,hw1,hv1,mul_one,hab]
  let c : ℂ := -(ρ:ℂ)/(den:ℂ)
  let δ : ℝ := ((n:ℝ)-3)*ρ/den-1
  have hδ : 0<δ := by
    dsimp [δ]
    apply sub_pos.mpr
    apply (lt_div_iff₀ hd).mpr
    dsimp [den]
    linarith
  have h0 (j:ZMod n) (hj:j≠0) : finiteMoment zz ww 0 j=0 := by
    dsimp only [zz,ww]; rw [blend_moment,hz0 j hj,hu0 j hj,mul_zero,mul_zero,add_zero]
  have h0' (j:ZMod n) (hj:j≠0) : finiteMoment zz ww j 0=0 := by
    have hh := congrArg (starRingEnd ℂ) (h0 j hj)
    unfold finiteMoment at hh ⊢
    simp only [map_sum,map_mul,map_zero,Complex.conj_ofReal,Complex.conj_conj] at hh
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  have hr (j:ZMod n) (hj:j≠0) : finiteMoment zz ww (-j) j=1 := by
    dsimp only [zz,ww]; rw [blend_moment,hzr j hj,hur j hj,mul_one,mul_one,← Complex.ofReal_add,hab]
    norm_num
  have hc (i j:ZMod n) (hi:i≠0) (hj:j≠0) (hij:i≠j) (hij':i≠-j) :
      finiteMoment zz ww i j=c := by
    dsimp only [zz,ww]; rw [blend_moment,hzc i j hi hj hij hij',huc i j hi hj hij hij']
    have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
    have hdC : (den:ℂ)≠0 := by exact_mod_cast hd.ne'
    by_cases h:D i=D j
    · rw [if_pos h,if_pos h]
      simp only [a,b,c,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
      field_simp
      ring
    · rw [if_neg h,if_neg h]
      simp only [a,b,c,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
      field_simp
      ring
  apply negative_margin ho hn B hB zz ww hww hww1 δ hδ
  funext d
  have he := odd_pair_negative ho zz ww c h0 h0' hr hc d
  rw [he]
  simp only [Pi.neg_apply,Pi.smul_apply,Pi.one_apply,Complex.real_smul,mul_one]
  change 1+((n:ℂ)-3)*c=-(δ:ℂ)
  simp [c,δ]
  ring

#print axioms blend_moment
#print axioms compensate
end WheelSquareCompensate

