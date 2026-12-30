import WheelTentKernel
import WheelGridMoments

noncomputable section
namespace WheelTentBudget
open scoped BigOperators
open Finset WheelTentKernel WheelWindowCoefficients WheelGridMoments

def δ (l:ℕ) : ℝ := 26*l/S l
def ρ (l:ℕ) : ℝ := (1-δ l)*(1-loss l 3/S l)

theorem budget (l:ℕ) (hl:31≤l) :
    0<δ l ∧ δ l<1 ∧ (947/1000:ℝ)<ρ l ∧ ρ l≤1 := by
  have hL : (31:ℝ)≤l := by exact_mod_cast hl
  have hS:0<S l := by unfold S; positivity
  have hbig : 35*(l:ℝ)<S l := by
    unfold S
    nlinarith [mul_nonneg (show 0≤(l:ℝ)-31 by linarith) (sq_nonneg (l:ℝ)),sq_nonneg ((l:ℝ)-31)]
  have hd0:0<δ l := div_pos (by positivity) hS
  have hd1:δ l<1 := (div_lt_one hS).mpr (by linarith)
  have h3 : loss l 3=9*(l:ℝ)-9 := by norm_num [loss]
  have h30 : 0<loss l 3 := by rw [h3]; linarith
  have h31 : loss l 3<S l := by rw [h3]; linarith
  have hterm : (35*(l:ℝ))/S l < 53/1000 := by
    apply (div_lt_iff₀ hS).mpr
    unfold S
    nlinarith [mul_nonneg (show 0≤(l:ℝ)-31 by linarith) (sq_nonneg (l:ℝ)),sq_nonneg ((l:ℝ)-31)]
  have he : δ l+loss l 3/S l <53/1000 := by
    unfold δ
    rw [← add_div]
    apply lt_trans (div_lt_div_of_pos_right _ hS) hterm
    rw [h3]; linarith
  have h3' : 0≤loss l 3/S l := div_nonneg h30.le hS.le
  refine ⟨hd0,hd1,?_,?_⟩
  · unfold ρ
    nlinarith [mul_nonneg hd0.le h3']
  · unfold ρ
    calc
      (1-δ l)*(1-loss l 3/S l) ≤ 1*(1-loss l 3/S l) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [(div_lt_one hS).mpr h31])
      _ ≤ 1 := by rw [one_mul]; linarith

/-- The three-mode grid is free from aliases whenever the window length
plus two is smaller than the grid order. This is the exact generalization
of the previous two-mode grid lemma. -/
theorem kernel_grid_three {s L:ℕ} [NeZero s] (hsize:L+2<s)
    (a:Fin L→ℝ) (η:Circle) (k:ℤ) (hk:|k|≤3) :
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

#print axioms budget
#print axioms kernel_grid_three
end WheelTentBudget
