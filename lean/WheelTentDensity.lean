import WheelTentBudget

noncomputable section
namespace WheelTentDensity
open scoped BigOperators
open Finset WheelTentKernel WheelTentBudget WheelGridMoments WheelWindowCoefficients

def window (l:ℕ) (i:Fin (2*l)) : ℝ := WheelTentKernel.a l i.val
def F (l k:ℕ) : ℝ := 1-loss l k/S l
def b (l k:ℕ) : ℝ := (1-δ l)*(F l 3-F l k)
def P (l:ℕ) (z:Circle) : ℝ :=
  (1-δ l)*Complex.normSq (amp (window l) z)/S l+δ l+
    2*b l 1*(z:ℂ).re+2*b l 2*((z:ℂ)^2).re

theorem coeff (l:ℕ) (hl:3≤l) (k:ℤ) (hk:|k|≤3) :
    (∑ p:Fin (2*l),∑ q:Fin (2*l),
      if (p.val:ℤ)-(q.val:ℤ)+k=0 then window l p*window l q else 0)=S l-loss l k.natAbs := by
  obtain ⟨hk1,hk2⟩:=abs_le.mp hk
  have he (j:ℕ) (hj:j≤3) : (∑ p:Fin (2*l),∑ q:Fin (2*l),
      if (p.val:ℤ)-(q.val:ℤ)+(j:ℤ)=0 then window l p*window l q else 0)=S l-loss l j := by
    simpa [window] using (coeff_shift (L:=2*l) (k:=j) (by omega) (WheelTentKernel.a l)).trans (autocorr l j hl hj)
  interval_cases k
  · simpa [sub_eq_add_neg] using (coeff_neg (window l) 3).trans (he 3 (by decide))
  · simpa [sub_eq_add_neg] using (coeff_neg (window l) 2).trans (he 2 (by decide))
  · simpa [sub_eq_add_neg] using (coeff_neg (window l) 1).trans (he 1 (by decide))
  · exact he 0 (by decide)
  · exact he 1 (by decide)
  · exact he 2 (by decide)
  · exact he 3 (by decide)

/-- Positivity proved with entirely rational coefficients. No numerical
trigonometric estimates or sine-function bounds are used. -/
theorem P_nonneg (l:ℕ) (hl:31≤l) (z:Circle) : 0≤P l z := by
  have hL : (31:ℝ)≤l := by exact_mod_cast hl
  have hS:0<S l := by unfold S; positivity
  obtain ⟨hd0,hd1,_,_⟩:=budget l hl
  have hb1 : b l 1=-(1-δ l)*(8*(l:ℝ)-9)/S l := by
    simp [b,F,loss]; field_simp [hS.ne']; ring
  have hb2 : b l 2=-(1-δ l)*(5*(l:ℝ)-7)/S l := by
    simp [b,F,loss]; field_simp [hS.ne']; ring
  have h1 : b l 1≤0 := by rw [hb1]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hS.le
  have h2 : b l 2≤0 := by rw [hb2]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hS.le
  have hz1 : (z:ℂ).re≤1 := by
    have h:=Complex.abs_re_le_norm (z:ℂ)
    rw [Circle.norm_coe] at h
    exact (le_abs_self _).trans h
  have hz2 : ((z:ℂ)^2).re≤1 := by
    have h:=Complex.abs_re_le_norm ((z:ℂ)^2)
    rw [norm_pow,Circle.norm_coe,one_pow] at h
    exact (le_abs_self _).trans h
  have hcorr : 0≤δ l+2*b l 1+2*b l 2 := by
    rw [hb1,hb2]
    apply (mul_nonneg_iff_of_pos_right hS).mp
    have he : δ l*S l=26*(l:ℝ) := by unfold δ; field_simp
    field_simp [hS.ne']
    nlinarith [mul_nonneg hd0.le (show 0≤(26*(l:ℝ)-32) by linarith)]
  have hk : 0≤(1-δ l)*Complex.normSq (amp (window l) z)/S l :=
    div_nonneg (mul_nonneg (by linarith) (Complex.normSq_nonneg _)) hS.le
  unfold P
  nlinarith [mul_nonneg (neg_nonneg.mpr h1) (sub_nonneg.mpr hz1),mul_nonneg (neg_nonneg.mpr h2) (sub_nonneg.mpr hz2)]

#print axioms coeff
#print axioms P_nonneg
end WheelTentDensity
