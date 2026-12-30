import WheelRationalKernel

noncomputable section
namespace WheelGridMoments
open scoped BigOperators
open Finset AddChar

def grid {s:ℕ} [NeZero s] (η:Circle) (j:ZMod s) : Circle :=
  η*ZMod.toCircle j

theorem grid_sum {s:ℕ} [NeZero s] (η:Circle) (k:ℤ) (hk:|k|<(s:ℤ)) :
    ∑ j:ZMod s,(grid η j:ℂ)^k = if k=0 then (s:ℂ) else 0 := by
  classical
  have hzero : (k:ZMod s)=0 ↔ k=0 := by
    constructor
    · intro h
      have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd k s).mp h
      by_contra hn
      have hh := Int.natAbs_le_of_dvd_ne_zero hdiv hn
      rw [Int.abs_eq_natAbs] at hk
      have hhh : k.natAbs < s := by exact_mod_cast hk
      exact (not_lt_of_ge (by simpa using hh)) hhh
    · rintro rfl; simp
  have he (j:ZMod s) : (grid η j:ℂ)^k=(η:ℂ)^k*ZMod.stdAddChar (j*(k:ZMod s)) := by
    simp only [grid,Circle.coe_mul,mul_zpow,← ZMod.stdAddChar_apply,← map_zsmul_eq_zpow,
      zsmul_eq_mul,mul_comm (k:ZMod s) j]
  simp_rw [he]
  rw [← mul_sum,AddChar.sum_mulShift (k:ZMod s) (ZMod.isPrimitive_stdAddChar s)]
  simp only [hzero,ZMod.card]
  split_ifs with h
  · simp [h]
  · simp

def amp {L:ℕ} (a:Fin L→ℝ) (z:Circle) : ℂ :=
  ∑ p:Fin L,(a p:ℂ)*(z:ℂ)^(p:ℕ)

def kernel {L:ℕ} (a:Fin L→ℝ) (z:Circle) : ℂ :=
  amp a z * starRingEnd ℂ (amp a z)

theorem kernel_nonneg {L:ℕ} (a:Fin L→ℝ) (z:Circle) :
    kernel a z = (Complex.normSq (amp a z):ℂ) := by
  exact Complex.mul_conj _

private theorem conj_pow (z:Circle) (p:ℕ) :
    starRingEnd ℂ ((z:ℂ)^p)=(z:ℂ)^(-(p:ℤ)) := by
  rw [map_pow,← Circle.coe_inv_eq_conj,Circle.coe_inv,zpow_neg,zpow_natCast,inv_pow]

/-- Expand the square magnitude into the Laurent autocorrelation. -/
theorem kernel_expansion {L:ℕ} (a:Fin L→ℝ) (z:Circle) (k:ℤ) :
    kernel a z*(z:ℂ)^k=
      ∑ p:Fin L,∑ q:Fin L,(a p*a q:ℝ)*(z:ℂ)^((p:ℕ)-(q:ℕ)+(k:ℤ)) := by
  unfold kernel amp
  simp only [map_sum,map_mul,Complex.conj_ofReal,conj_pow,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  push_cast
  have hz : (z:ℂ)≠0 := Circle.coe_ne_zero z
  rw [← zpow_natCast (z:ℂ) (p:ℕ),sub_eq_add_neg,zpow_add₀ hz,zpow_add₀ hz]
  ring

/-- No frequency aliasing: a rotated grid reads a genuine Laurent
coefficient of the nonnegative polynomial for any |k|≤2. -/
theorem kernel_grid {s L:ℕ} [NeZero s] (hsize:L+1<s)
    (a:Fin L→ℝ) (η:Circle) (k:ℤ) (hk:|k|≤2) :
    ∑ j:ZMod s,kernel a (grid η j)*(grid η j:ℂ)^k =
      (s:ℂ)*∑ p:Fin L,∑ q:Fin L,if (p:ℕ)-(q:ℕ)+(k:ℤ)=0 then (a p*a q:ℝ) else 0 := by
  simp_rw [kernel_expansion]
  rw [sum_comm]
  simp_rw [sum_comm (s:=(univ:Finset (ZMod s))) (t:=(univ:Finset (Fin L))),← mul_sum]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [grid_sum η _ (by have hp:=p.isLt; have hq:=q.isLt; have hkk:=abs_le.mp hk; apply abs_lt.mpr; omega)]
  split_ifs <;> simp [mul_comm]

#print axioms grid_sum
#print axioms kernel_expansion
#print axioms kernel_grid
end WheelGridMoments
