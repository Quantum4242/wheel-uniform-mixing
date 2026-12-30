import CyclePilotCorrelatedMassMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

/-! Arithmetic after the spectral partition, plus the biased clock
calculation for n = 4m with m odd. T denotes n/2 - 2.
The Fourier, phase-rank and density bridges are separate analytic arguments. -/
noncomputable section
namespace WheelClock
open CyclePilotCorrelatedCategories

theorem rim_rank_exclusion {n rank support : ℕ} (hp : 0 < rank) (hr : rank < n)
    (count : (n+1)*rank = n*support) : False := by
  have h : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hd : n ∣ rank := h.dvd_of_dvd_mul_right ⟨support, by rw [Nat.mul_comm rank, count]⟩
  exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd hp hd)

theorem matched_mass {m n r : ℝ} (hn : 3 < n) (hr : 0 < r)
    (hr1 : r ≤ 1) (hm : 1 < m) (budget : m < (n-2)*r) :
    ∃ b a : ℝ, 0 < b ∧ 0 ≤ a ∧ b + a < 1 ∧
        -b/(m-1)+a = -1/(n-3) ∧ -b*r/(m-1) = -1/(n-3) := by
  have dn : 0 < n-3 := by linarith
  have dm : 0 < m-1 := by linarith
  refine ⟨(m-1)/((n-3)*r),(1-r)/((n-3)*r),by positivity,
    div_nonneg (by linarith) (by positivity),?_,?_,?_⟩
  · rw [← add_div, div_lt_iff₀ (by positivity : 0 < (n-3)*r)]
    linarith
  · field_simp
    ring
  · field_simp


theorem marginal_bounds {T E : ℝ} (ht : 12 ≤ T) (hE : 1 < E) (he : E < T) :
    0 < marginal E (-1/T) ∧ marginal E (-1/T) < 1 := by
  have h0 : 0 < E := by linarith
  have t0 : 0 < T := by linarith
  have h : marginal E (-1/T) = (T+1-E)/(T*E) := by
    unfold marginal
    field_simp
    ring
  rw [h]
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_iff₀ (by positivity : 0 < T*E)]
    nlinarith

theorem mass_product {T E O : ℝ} (ht : 12 ≤ T) (hE : 1 < E) (hO : 1 < O)
    (he : E < T) (ho : O < T) (s t : Bool) :
    0 < mass E O (-1/T) ((-1/T)^2) s t := by
  let c := -1/T
  obtain ⟨e0,e1⟩ := marginal_bounds ht hE he
  obtain ⟨o0,o1⟩ := marginal_bounds ht hO ho
  have h : joint E O c (c^2) = marginal E c * marginal O c := by
    simp only [joint,marginal,div_eq_mul_inv,mul_inv_rev]
    ring
  change 0 < mass E O c (c^2) s t
  change 0 < marginal E c at e0
  change 0 < marginal O c at o0
  change marginal E c < 1 at e1
  change marginal O c < 1 at o1
  cases s <;> cases t <;> simp only [mass,h]
  · nlinarith [mul_pos (sub_pos.mpr e1) (sub_pos.mpr o1)]
  · nlinarith [mul_pos (sub_pos.mpr e1) o0]
  · nlinarith [mul_pos e0 (sub_pos.mpr o1)]
  · exact mul_pos e0 o0

theorem interpolated_mass {T E O d : ℝ} (ht : 12 ≤ T) (hE : 1 < E) (hO : 1 < O)
    (he : E < T) (ho : O < T) (lo : (-1/T)^2 < d) (hi : d < 2/(T*(T-1)))
    (s t : Bool) : 0 < mass E O (-1/T) d s t := by
  let a := (-1/T)^2
  let b := 2/(T*(T-1))
  let f := fun z => mass E O (-1/T) z s t
  have ha : 0 < f a := mass_product ht hE hO he ho s t
  have hb : 0 < f b := by
    have p := parity_mass_margin (T+1) E O (by linarith) hE hO
      (by linarith) (by linarith) s t
    rw [show T+1-1 = T by ring, show T+1-2 = T-1 by ring] at p
    exact p
  have lin : (b-a)*f d = (b-d)*f a + (d-a)*f b := by
    dsimp only [f]
    cases s <;> cases t <;> simp only [mass,joint,div_eq_mul_inv] <;> ring
  have hp : 0 < (b-a)*f d := lin.symm ▸ add_pos
    (mul_pos (sub_pos.mpr hi) ha) (mul_pos (sub_pos.mpr lo) hb)
  exact pos_of_mul_pos_right hp (sub_nonneg.mpr (le_of_lt (lt_trans lo hi)))

theorem bias_solution (T : ℝ) (ht : 12 ≤ T) :
    ∃ x d : ℝ, 0 < x ∧ (2*T+5)*x^2 < 1 ∧ (-1/T)^2 < d ∧
      d < 2/(T*(T-1)) ∧
      2 + 2*T*(-1/T) = 0 ∧
      4*(-1/T) + (2*T-2)*d + x*(d-(-1/T)) = 0 ∧
      2*(-1/T) + 2*T*d + x*((-1/T)-1) = 0 := by
  let x := Real.sqrt (T^2+4)-T
  have t0 : 0 < T := by linarith
  have t1 : 0 < T-1 := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ T^2+4 by positivity)
  have sp := Real.sqrt_nonneg (T^2+4)
  have hx : 0 < x := by
    dsimp [x]
    nlinarith
  have eq : x^2 + 2*T*x = 4 := by
    dsimp [x]
    nlinarith
  have htx : T*x < 2 := by nlinarith [sq_pos_of_pos hx]
  refine ⟨x,(2+(T+1)*x)/(2*T^2),hx,?_,?_,?_,?_,?_,?_⟩
  · have h1 : 4*(2*T+5) < T^2 := by nlinarith
    have h2 : (T*x)^2 < 4 := by nlinarith [mul_pos t0 hx]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg T)
    nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < 2*T+5 by positivity)]
  · field_simp
    nlinarith
  · field_simp
    nlinarith [mul_lt_mul_of_pos_left htx t0]
  · field_simp
    ring
  · field_simp
    linear_combination (T+1) * eq
  · field_simp
    ring

/-- The two correlated finite character categories, a positive Haar
reserve, a legal bias amplitude and all three lag cancellations. -/
theorem fourfold_moments (T E O : ℝ) (ht : 12 ≤ T)
    (hE : 1 < E) (hO : 1 < O) (he : E < T) (ho : O < T) :
    ∃ x d ε : ℝ, 0 < x ∧ (2*T+5)*x^2 < 1 ∧ 0 < ε ∧ ε < 1 ∧
    2 + 2*T*(-1/T) = 0 ∧
    4*(-1/T) + (2*T-2)*d + x*(d-(-1/T)) = 0 ∧
    2*(-1/T) + 2*T*d + x*((-1/T)-1) = 0 ∧
    ∃ P : Bool → Bool → ℝ, (∀ s t, 0 ≤ P s t) ∧
    (∑ s : Bool, ∑ t : Bool, P s t) = 1 ∧
    ∀ zE zO : Bool, (1-ε)*(∑ s : Bool, ∑ t : Bool,
      P s t * factor E s zE * factor O t zO) =
        if zE then (if zO then 1-ε else -1/T) else (if zO then -1/T else d) := by
  obtain ⟨x,d,xp,xb,lo,hi,A,B,C⟩ := bias_solution T ht
  obtain ⟨ε,hε,hε1,P,hn,ho',hm⟩ := strict_slack E O (-1/T) d hE hO
    (interpolated_mass ht hE hO he ho lo hi)
  exact ⟨x,d,ε,xp,xb,hε,hε1,A,B,C,P,hn,ho',hm⟩

#print axioms fourfold_moments
#print axioms rim_rank_exclusion
#print axioms matched_mass
#print axioms interpolated_mass
#print axioms bias_solution
end WheelClock

