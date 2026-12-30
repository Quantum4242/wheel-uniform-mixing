import WheelTentBudget
import WheelWindowCoefficients

noncomputable section
namespace WheelRationalMixture
open scoped BigOperators
open Finset WheelGridMoments WheelTentBudget WheelWindowCoefficients
set_option maxHeartbeats 1500000
variable {K:Type} [Fintype K]

def autocorr (L:ℕ) (a:ℕ→ℤ) (k:ℕ) : ℤ := ∑ i∈range (L-k),a i*a (i+k)
def window (L:ℕ) (a:ℕ→ℤ) (i:Fin L) : ℝ := a i.val
def combined (L:ℕ) (a:K→ℕ→ℤ) (u:K→ℕ) (k:ℕ) : ℤ := ∑ j,(u j:ℤ)*autocorr L (a j) k

/-- A small weighted sum of integer-window squares gives a normalized
nonnegative distribution with matched Fourier moments, provided only
four exact integer autocorrelations are checked. -/
def weight {s:ℕ} [NeZero s] (L D:ℕ) (a:K→ℕ→ℤ) (u:K→ℕ) (η:Circle) (j:ZMod s) : ℝ :=
  (∑ r,(u r:ℝ)*Complex.normSq (amp (window L (a r)) (grid η j)))/(D:ℝ)/s

theorem weight_nonneg {s:ℕ} [NeZero s] (L D:ℕ) (a:K→ℕ→ℤ) (u:K→ℕ) (η:Circle) (j:ZMod s) :
    0≤weight L D a u η j := by
  unfold weight
  exact div_nonneg (div_nonneg (sum_nonneg (fun r _=>mul_nonneg (by positivity) (Complex.normSq_nonneg _))) (by positivity)) (by positivity)

theorem coeff (L:ℕ) (hL:3≤L) (a:ℕ→ℤ) (k:ℤ) (hk:|k|≤3) :
    (∑ p:Fin L,∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)+k=0 then window L a p*window L a q else 0)=
      (autocorr L a k.natAbs:ℝ) := by
  obtain ⟨hk1,hk2⟩:=abs_le.mp hk
  have he (j:ℕ) (hj:j≤3) :
      (∑ p:Fin L,∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)+(j:ℤ)=0 then window L a p*window L a q else 0)=
      (autocorr L a j:ℝ) := by
    rw [show (∑ p:Fin L,∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)+(j:ℤ)=0 then window L a p*window L a q else 0)=
      ∑ i∈range (L-j),(a i:ℝ)*(a (i+j):ℝ) by exact coeff_shift (by omega) (fun i=>(a i:ℝ))]
    simp [autocorr]
  interval_cases k
  · simpa [sub_eq_add_neg] using (coeff_neg (window L a) 3).trans (he 3 (by decide))
  · simpa [sub_eq_add_neg] using (coeff_neg (window L a) 2).trans (he 2 (by decide))
  · simpa [sub_eq_add_neg] using (coeff_neg (window L a) 1).trans (he 1 (by decide))
  · exact he 0 (by decide)
  · exact he 1 (by decide)
  · exact he 2 (by decide)
  · exact he 3 (by decide)

theorem matched {s:ℕ} [NeZero s] (L D C:ℕ) (hL:3≤L) (hsize:L+2<s) (hD:0<D)
    (a:K→ℕ→ℤ) (u:K→ℕ)
    (hcoeff:∀ k:Fin 4,combined L a u k.val=if k.val=0 then (D:ℤ) else C)
    (η:Circle) (k:ℤ) (hk:|k|≤3) :
    ∑ j:ZMod s,(weight L D a u η j:ℂ)*(grid η j:ℂ)^k =
      if k=0 then 1 else (C:ℂ)/D := by
  have hs:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  have hDc:(D:ℂ)≠0 := by exact_mod_cast hD.ne'
  have hker (r:K) : ∑ j:ZMod s,(Complex.normSq (amp (window L (a r)) (grid η j)):ℂ)*(grid η j:ℂ)^k =
      (s:ℂ)*(autocorr L (a r) k.natAbs:ℂ) := by
    simp_rw [← kernel_nonneg]
    rw [kernel_grid_three hsize _ _ _ hk,coeff L hL _ _ hk]
    push_cast
    rfl
  simp only [weight,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc,← mul_sum,hker]
  have he : (∑ r:K,(u r:ℂ)*((s:ℂ)*(autocorr L (a r) k.natAbs:ℂ))) =
      (s:ℂ)*(combined L a u k.natAbs:ℂ) := by
    unfold combined
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  rw [he]
  have hk':k.natAbs<4 := by rw [Int.abs_eq_natAbs] at hk; omega
  have hc:=hcoeff ⟨k.natAbs,hk'⟩
  change combined L a u k.natAbs=if k.natAbs=0 then (D:ℤ) else C at hc
  by_cases h:k=0
  · have hn : k.natAbs=0 := Int.natAbs_eq_zero.mpr h
    rw [if_pos hn] at hc
    rw [if_pos h,hc]
    push_cast
    field_simp
  · have hn : k.natAbs≠0 := fun hh=>h (Int.natAbs_eq_zero.mp hh)
    rw [if_neg hn] at hc
    rw [if_neg h,hc]; push_cast; field_simp

#print axioms matched
#print axioms weight_nonneg
end WheelRationalMixture
