import CyclePilotCorrelation
import Mathlib.Tactic
noncomputable section
open scoped BigOperators Matrix
namespace WheelFourier
open Finset AddChar CyclePilotFourier
variable {n : ℕ} [NeZero n]

def amp (v : ZMod n → ℂ) (x : ZMod n) : ℂ :=
    (n : ℂ)⁻¹ * ∑ j, v j * χ (x*j)

def corr (v : ZMod n → ℂ) (d : ZMod n) : ℂ :=
    ∑ j, v (j+d) * starRingEnd ℂ (v j)

private theorem char_conj (k : ZMod n) : starRingEnd ℂ (χ k) = χ (-k) := by
  change starRingEnd ℂ (ZMod.stdAddChar k) = ZMod.stdAddChar (-k)
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem product_sum (v : ZMod n → ℂ) (x : ZMod n) :
    (∑ k, v k * χ (x*k)) * starRingEnd ℂ (∑ k, v k * χ (x*k)) =
    ∑ d, χ (x*d) * corr v d := by
  rw [map_sum, sum_mul]
  simp_rw [mul_sum, map_mul, char_conj]
  rw [sum_comm]
  have hl (k : ZMod n) :
      (∑ l : ZMod n, (v l * χ (x*l)) * (starRingEnd ℂ (v k) * χ (-(x*k)))) =
      ∑ d : ZMod n, χ (x*d) * (v (k+d) * starRingEnd ℂ (v k)) := by
    refine Fintype.sum_equiv (Equiv.addRight k).symm _ _ fun l => ?_
    have he : (Equiv.addRight k).symm l = l-k := by simp [sub_eq_add_neg]
    rw [he]
    rw [show k + (l-k) = l by ring, show x*(l-k) = x*l + -(x*k) by ring,
      show χ (x*l + -(x*k)) = χ (x*l) * χ (-(x*k)) from ZMod.stdAddChar.map_add_eq_mul _ _]
    ring
  simp_rw [hl]
  rw [sum_comm]
  simp only [corr, mul_sum]

theorem probability_fourier (v : ZMod n → ℂ) (x : ZMod n) :
    (n : ℂ)^2 * (Complex.normSq (amp v x) : ℂ) = ∑ d, χ (x*d) * corr v d := by
  rw [amp, ← Complex.mul_conj, map_mul]
  have hInv : starRingEnd ℂ ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
  rw [hInv]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  calc
    _ = (∑ k, v k * χ (x*k)) * starRingEnd ℂ (∑ k, v k * χ (x*k)) := by field_simp
    _ = _ := product_sum v x

theorem corr_zero (v : ZMod n → ℂ) :
    corr v 0 = ∑ j, (Complex.normSq (v j) : ℂ) := by
  simp [corr, Complex.mul_conj]

variable {K : Type*} [Fintype K]

theorem average_of_corr (v : K → ZMod n → ℂ) (w : K → ℝ)
    (h : ∀ d, ∑ a, (w a : ℂ) * corr (v a) d =
      if d=0 then (n : ℂ)^2 / (n+1) else 0) (x : ZMod n) :
    (∑ a, w a * Complex.normSq (amp (v a) x)) = 1/(n+1:ℝ) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have eqA : (n:ℂ)^2 * (∑ a, (w a:ℂ) * (Complex.normSq (amp (v a) x):ℂ)) =
      (n:ℂ)^2 /(n+1) := by
    calc
      _ = ∑ a, (w a:ℂ) * ((n:ℂ)^2*(Complex.normSq (amp (v a) x):ℂ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        ring
      _ = ∑ d, χ (x*d) * ∑ a, (w a:ℂ) * corr (v a) d := by
        simp_rw [probability_fourier, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro a _
        ring
      _ = _ := by simp [h, mul_ite, sum_ite_eq']
  have eh : (∑ a, (w a:ℂ) * (Complex.normSq (amp (v a) x):ℂ)) = 1/(n+1:ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [eqA]
    ring
  apply Complex.ofReal_injective
  push_cast
  exact eh

theorem corr_of_average (v : K → ZMod n → ℂ) (w : K → ℝ)
    (hu : ∀ x, ∑ a,w a * Complex.normSq (amp (v a) x)=1/(n+1:ℝ)) :
    ∀ d, ∑ a,(w a:ℂ)*corr (v a) d =
      if d=0 then (n:ℂ)^2/(n+1) else 0 := by
  let c : ZMod n → ℂ := fun d=>∑ a,(w a:ℂ)*corr (v a) d
  let u : ZMod n → ℂ := fun d=>if d=0 then (n:ℂ)^2/(n+1) else 0
  have hf (x:ZMod n) : ∑ d, χ (x*d)*c d = (n:ℂ)^2/(n+1) := by
    have ha : ∑ a,(w a:ℂ)*(Complex.normSq (amp (v a) x):ℂ) = 1/(n+1:ℂ) := by
      have hh := congrArg Complex.ofReal (hu x)
      push_cast at hh
      exact hh
    calc
      _ = ∑ a,(w a:ℂ)*∑ d,χ (x*d)*corr (v a) d := by
        simp_rw [c,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro d _
        ring
      _ = (n:ℂ)^2*(∑ a,(w a:ℂ)*(Complex.normSq (amp (v a) x):ℂ)) := by
        simp_rw [← probability_fourier,mul_sum]
        apply sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [ha]; ring
  have hv : (CyclePilotFourier.F : Matrix (ZMod n) (ZMod n) ℂ) *ᵥ c =
      CyclePilotFourier.F *ᵥ u := by
    funext x
    simp [Matrix.mulVec,dotProduct,F,u,hf,mul_ite,sum_ite_eq']
  have he := congrArg (fun f=> CyclePilotFourier.G *ᵥ f) hv
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,GF,Matrix.one_mulVec,Matrix.one_mulVec] at he
  exact fun d=>congrFun he d

#print axioms corr_of_average
#print axioms probability_fourier
#print axioms corr_zero
#print axioms average_of_corr
end WheelFourier

