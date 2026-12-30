import WheelSquareAtom
import WheelMatchedKernel

noncomputable section
namespace WheelSquareGrid
open scoped BigOperators
open Finset AddChar WheelSquareAtom WheelSquareTag WheelLabelLaw WheelOddReference WheelPhaseLaw
open WheelGridMoments WheelMatchedKernel WheelRationalKernel
open CyclePilotCharacterWindow CyclePilotCorrelation WheelOddFamilies WheelSquareCompensate

/-- Both shifted grids are obtained by choosing an s-th root of the
specified physical sign, then dividing out the character at one. -/
def rootSign (s:ℕ) (b:Bool) : Circle :=
  Circle.exp ((sign b:ℂ).arg/s)

theorem rootSign_pow {s:ℕ} [NeZero s] (b:Bool) : rootSign s b^s=sign b := by
  unfold rootSign
  rw [← Circle.exp_natCast_mul]
  have hs : (s:ℝ)≠0 := by exact_mod_cast NeZero.ne s
  rw [show (s:ℝ)*((sign b:ℂ).arg/s)=(sign b:ℂ).arg by field_simp,Circle.exp_arg]

def shiftedGrid {s:ℕ} [NeZero s] (v:Circle) (b:Bool) (j:ZMod s) : Circle :=
  grid (v⁻¹*rootSign s b) j

theorem shiftedGrid_sign {s:ℕ} [NeZero s] (v:Circle) (b:Bool) (j:ZMod s) :
    (v*shiftedGrid v b j)^s=sign b := by
  have h : ZMod.toCircle j ^ s = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  have he : v*shiftedGrid v b j=rootSign s b*ZMod.toCircle j := by
    simp [shiftedGrid,grid,← mul_assoc]
  rw [he,mul_pow,rootSign_pow,h,mul_one]

theorem shiftedGrid_clock {s:ℕ} [NeZero s] (v:Circle) (b:Bool) (j:ZMod s) :
    (v*shiftedGrid v b j)^(s:ℤ)∈clockSet := by
  rw [zpow_natCast,shiftedGrid_sign]
  change (sign b:ℂ).re=0
  rw [sign_coe]
  cases b <;> simp

theorem shifted_uniform_moment {s:ℕ} [NeZero s] (hs:2<s) (v:Circle) (b:Bool)
    (k:ℤ) (hk:|k|≤2) :
    ∑ j:ZMod s,(1/(s:ℂ))*(shiftedGrid v b j:ℂ)^k = if k=0 then 1 else 0 := by
  simp only [shiftedGrid]
  have h : (2:ℤ)<s := by exact_mod_cast hs
  rw [← mul_sum,grid_sum _ _ (lt_of_le_of_lt hk h)]
  have hsc:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  split_ifs <;> simp [hsc]

theorem shifted_matched_moment {s l:ℕ} [NeZero s] (he:s=2*l+2) (hl:5≤l)
    (v:Circle) (b:Bool) (k:ℤ) (hk:|k|≤2) :
    ∑ j:ZMod s,(weight (l:=l) (v⁻¹*rootSign s b) j:ℂ)*(shiftedGrid v b j:ℂ)^k =
      if k=0 then 1 else (rho l:ℂ) := matched_moment he hl _ k hk

variable {n:ℕ} [NeZero n] {F:Type} [AddCommGroup F]

/-- Exact pair readout of a shifted phase atom, with signed powers
rather than expanded trigonometry. -/
theorem nonzero_pair (f:ZMod n→F) (a:F) (s:ℤ) (χ:AddChar F Circle) (u:Circle)
    (i j:ZMod n) (hi:i≠0) (hj:j≠0) :
    coefficients (squareAtom f a s χ u) i*starRingEnd ℂ (coefficients (squareAtom f a s χ u) j)=
      (χ (f i-f j):ℂ)*(u:ℂ)^(dLabel i-dLabel j) := by
  rw [squareAtom_nonzero _ _ _ _ _ i hi,squareAtom_nonzero _ _ _ _ _ j hj]
  have h (v:Circle) : starRingEnd ℂ (v:ℂ)=(v:ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj,Circle.coe_inv]
  rw [map_mul,map_zpow₀,h,h,sub_eq_add_neg,map_add_eq_mul,map_neg_eq_inv,Circle.coe_mul,Circle.coe_inv,
    zpow_sub₀ (Circle.coe_ne_zero u),inv_zpow]
  ring

theorem zero_pair (f:ZMod n→F) (a:F) (s:ℕ) (hs:q n=(s:ℝ))
    (χ:AddChar F Circle) (u:Circle) (b:Bool) (hclock:(χ a*u)^s=sign b)
    (j:ZMod n) (hj:j≠0) :
    coefficients (squareAtom f a s χ u) 0*starRingEnd ℂ (coefficients (squareAtom f a s χ u) j)=
      (sign b:ℂ)/(s:ℂ)*(χ (a-f j):ℂ)*(u:ℂ)^(1-dLabel j) := by
  have hc : (χ a*u)^(s:ℤ)∈clockSet := by
    rw [zpow_natCast,hclock]
    change (sign b:ℂ).re=0
    rw [sign_coe]
    cases b <;> simp
  have hs' : q n=((s:ℤ):ℝ) := by simpa using hs
  rw [squareAtom_zero f a s hs' χ u hc,squareAtom_nonzero _ _ _ _ _ j hj]
  have h (v:Circle) : starRingEnd ℂ (v:ℂ)=(v:ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj,Circle.coe_inv]
  have hp : ((χ a*u:Circle):ℂ)^(1+(s:ℤ))=((χ a*u:Circle):ℂ)*(sign b:ℂ) := by
    rw [zpow_add₀ (Circle.coe_ne_zero _),zpow_one,zpow_natCast,← Circle.coe_pow,hclock]
  rw [hp,map_mul,map_zpow₀,h,h,sub_eq_add_neg,map_add_eq_mul,map_neg_eq_inv]
  simp only [Circle.coe_mul,Circle.coe_inv,zpow_sub₀ (Circle.coe_ne_zero u),zpow_one,inv_zpow]
  push_cast
  ring

#print axioms rootSign_pow
#print axioms shiftedGrid_sign
#print axioms shifted_uniform_moment
#print axioms shifted_matched_moment
#print axioms nonzero_pair
#print axioms zero_pair
end WheelSquareGrid
