import WheelGridMoments
import WheelWindowCoefficients

noncomputable section
namespace WheelMatchedKernel
open scoped BigOperators
open Finset WheelRationalKernel WheelWindowCoefficients WheelGridMoments

def window (l:ℕ) (i:Fin (2*l)) : ℝ := a l i.val

def C (l:ℕ) (k:ℤ) : ℝ :=
  if k=0 then 2*S l else if |k|=1 then S l+T l else 2*T l

theorem coeff (l:ℕ) (hl:5≤l) (k:ℤ) (hk:|k|≤2) :
    (∑ p:Fin (2*l),∑ q:Fin (2*l),
      if (p.val:ℤ)-(q.val:ℤ)+k=0 then window l p*window l q else 0)=C l k := by
  classical
  obtain ⟨hk1,hk2⟩ := abs_le.mp hk
  have c0 : (∑ p:Fin (2*l),∑ q:Fin (2*l),if (p.val:ℤ)-(q.val:ℤ)+(0:ℤ)=0
        then window l p*window l q else 0)=2*S l := by
    simpa [window] using (coeff_shift (L:=2*l) (k:=0) (by omega) (a l)).trans (by
      simp [a_norm hl])
  have c1 : (∑ p:Fin (2*l),∑ q:Fin (2*l),if (p.val:ℤ)-(q.val:ℤ)+(1:ℤ)=0
        then window l p*window l q else 0)=S l+T l := by
    simpa [window] using (coeff_shift (L:=2*l) (k:=1) (by omega) (a l)).trans (a_adjacent hl)
  have c2 : (∑ p:Fin (2*l),∑ q:Fin (2*l),if (p.val:ℤ)-(q.val:ℤ)+(2:ℤ)=0
        then window l p*window l q else 0)=2*T l := by
    simpa [window] using (coeff_shift (L:=2*l) (k:=2) (by omega) (a l)).trans (a_distance_two hl)
  interval_cases k
  · simpa [C,sub_eq_add_neg] using (coeff_neg (window l) 2).trans (by simpa using c2)
  · simpa [C,sub_eq_add_neg] using (coeff_neg (window l) 1).trans (by simpa using c1)
  · simpa [C] using c0
  · simpa [C] using c1
  · simpa [C] using c2

theorem raw_grid {s l:ℕ} [NeZero s] (he:s=2*l+2) (hl:5≤l) (η:Circle)
    (k:ℤ) (hk:|k|≤2) :
    ∑ j:ZMod s,(Complex.normSq (amp (window l) (grid η j)):ℂ)*(grid η j:ℂ)^k =
      (s:ℂ)*(C l k:ℂ) := by
  simp_rw [← kernel_nonneg]
  rw [kernel_grid (by omega) _ _ _ hk,coeff l hl k hk]

theorem grid_neg {s:ℕ} [NeZero s] (η:Circle) (j:ZMod s) :
    grid (-η) j= -(grid η j) := by simp [grid]

/-- Average the window and its half-turn with exact rational weights.
This gives identical first and second Fourier coefficients. -/
def blend (l:ℕ) : ℝ := 2*T l/(S l+T l)
def wp (l:ℕ) : ℝ := (1+blend l)/2
def wm (l:ℕ) : ℝ := (1-blend l)/2

def weight {s l:ℕ} [NeZero s] (η:Circle) (j:ZMod s) : ℝ :=
  (wp l*Complex.normSq (amp (window l) (grid η j))+
    wm l*Complex.normSq (amp (window l) (grid (-η) j)))/(2*S l*s)

private theorem S_pos {l:ℕ} (hl:5≤l) : 0<S l := by
  have h:(5:ℝ)≤l := by exact_mod_cast hl
  unfold S; linarith
private theorem T_pos {l:ℕ} (hl:5≤l) : 0<T l := by
  have h:(5:ℝ)≤l := by exact_mod_cast hl
  simp only [T,S]; linarith
private theorem T_le_S (l:ℕ) : T l≤S l := by unfold T; linarith

theorem weight_nonneg {s l:ℕ} [NeZero s] (hl:5≤l) (η:Circle) (j:ZMod s) :
    0≤weight (l:=l) η j := by
  have hs0:(0:ℝ)<s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hden : 0<S l+T l := add_pos (S_pos hl) (T_pos hl)
  have ht0 : 0≤blend l := div_nonneg (by linarith [T_pos hl]) hden.le
  have ht1 : blend l≤1 := (div_le_one₀ hden).mpr (by linarith [T_le_S l])
  have hp : 0≤wp l := by unfold wp; linarith
  have hm : 0≤wm l := by unfold wm; linarith
  unfold weight
  exact div_nonneg (add_nonneg (mul_nonneg hp (Complex.normSq_nonneg _))
    (mul_nonneg hm (Complex.normSq_nonneg _))) (mul_nonneg (mul_nonneg (by norm_num) (S_pos hl).le) hs0.le)

private theorem halfturn_moment {s l:ℕ} [NeZero s] (he:s=2*l+2) (hl:5≤l) (η:Circle)
    (k:ℤ) (hk:|k|≤2) :
    ∑ j:ZMod s,(Complex.normSq (amp (window l) (grid (-η) j)):ℂ)*(grid η j:ℂ)^k =
      (-1:ℂ)^k*((s:ℂ)*(C l k:ℂ)) := by
  rw [← raw_grid he hl (-η) k hk,mul_sum]
  apply sum_congr rfl
  intro j _
  have hz : (grid η j:ℂ)=(-1:ℂ)*(grid (-η) j:ℂ) := by simp [grid_neg]
  -- Rewrite just the phase power, not the kernel argument.
  have hp : (grid η j:ℂ)^k=(-1:ℂ)^k*(grid (-η) j:ℂ)^k := by rw [hz,mul_zpow]
  rw [hp]
  ring

theorem matched_moment {s l:ℕ} [NeZero s] (he:s=2*l+2) (hl:5≤l) (η:Circle)
    (k:ℤ) (hk:|k|≤2) :
    ∑ j:ZMod s,(weight (l:=l) η j:ℂ)*(grid η j:ℂ)^k =
      if k=0 then 1 else (rho l:ℂ) := by
  have hs0:(0:ℝ)<s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hSc:(S l:ℂ)≠0 := by exact_mod_cast (S_pos hl).ne'
  have hsc:(s:ℂ)≠0 := by exact_mod_cast hs0.ne'
  have hSumc:((S l+T l:ℝ):ℂ)≠0 := by exact_mod_cast (add_pos (S_pos hl) (T_pos hl)).ne'
  have hSumc' : (S l:ℂ)+(T l:ℂ)≠0 := by simpa using hSumc
  have hsum :
      (∑ j:ZMod s,(weight (l:=l) η j:ℂ)*(grid η j:ℂ)^k)=
      ((wp l:ℂ)*((s:ℂ)*(C l k:ℂ))+
       (wm l:ℂ)*((-1:ℂ)^k*((s:ℂ)*(C l k:ℂ))))/(2*(S l:ℂ)*(s:ℂ)) := by
    have hlocal (j:ZMod s) : (weight (l:=l) η j:ℂ)*(grid η j:ℂ)^k=
        (1/(2*(S l:ℂ)*(s:ℂ)))*
        ((wp l:ℂ)*((Complex.normSq (amp (window l) (grid η j)):ℂ)*(grid η j:ℂ)^k)+
         (wm l:ℂ)*((Complex.normSq (amp (window l) (grid (-η) j)):ℂ)*(grid η j:ℂ)^k)) := by
      simp only [weight,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
      ring
    simp_rw [hlocal]
    rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,raw_grid he hl η k hk,halfturn_moment he hl η k hk]
    ring
  rw [hsum]
  obtain ⟨hk1,hk2⟩ := abs_le.mp hk
  interval_cases k <;> simp [C,wp,wm,blend,rho] <;>
    push_cast <;> field_simp [hSc,hsc,hSumc,hSumc'] <;> ring

theorem weights_mass {s l:ℕ} [NeZero s] (he:s=2*l+2) (hl:5≤l) (η:Circle) :
    ∑ j:ZMod s,weight (l:=l) η j=1 := by
  have h := matched_moment he hl η 0 (by norm_num)
  simp only [zpow_zero,mul_one,ite_true] at h
  exact_mod_cast h

#print axioms coeff
#print axioms raw_grid
#print axioms weight_nonneg
#print axioms matched_moment
#print axioms weights_mass
end WheelMatchedKernel
