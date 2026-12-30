import WheelPuncturedLargePrime
noncomputable section
namespace WheelPuncturedLargePrime
open scoped BigOperators
open Finset CyclePilotCoreFiniteRetarget WheelPuncturedPrimeStep WheelOddFamilies WheelPuncturedLaw
/-- A margin of one fifth on the odd base, already provided by the
cycle construction, suffices to finish any new prime p ≥ 11. No
prime-threshold schedule is needed for the final introduction. -/
theorem mediumPrimeLaw {m p:ℕ} [NeZero m] [NeZero (2*m)] [NeZero p]
    [NeZero (m*p)] [NeZero (2*(m*p))] {A:Type} [Fintype A]
    (L:FiniteMarginLaw m A (1/5) ∅)
    (hm:3≤m) (ho:Odd m) (hp:p.Prime) (hp11:11≤p) (hc:m.Coprime p)
    : HasPuncture (m*p) := by
  obtain ⟨h,rfl⟩ := hp.odd_of_ne_two (by omega)
  letI : Fact (Nat.Prime (2*h+1)) := ⟨hp⟩
  let p:ℝ := 2*h+1
  have hpR : (11:ℝ)≤p := by dsimp [p]; exact_mod_cast hp11
  have hmR : (3:ℝ)≤m := by exact_mod_cast hm
  let μ : ℝ := (5*p-(2*(2:ℝ)+1)*(2*(2:ℝ)+3))/(p-(2*(2:ℝ)+1)-(2*(2:ℝ)+3)+5)
  have hmean : μ=5 := by
    dsimp [μ]
    have hn : p-(2*(2:ℝ)+1)-(2*(2:ℝ)+3)+5≠0 := by linarith
    rw [show 5*p-(2*(2:ℝ)+1)*(2*(2:ℝ)+3)=5*(p-7) by ring,show p-(2*(2:ℝ)+1)-(2*(2:ℝ)+3)+5=p-7 by ring]
    field_simp [show p-7≠0 by linarith]
  have hstrict : (5:ℝ)<p-μ := by rw [hmean]; linarith
  obtain ⟨J,inst,⟨W⟩⟩ := adjacent_punctured_step (m:=m) h 2 (by omega) ho hc
    (by decide) (by omega) 5 (by norm_num) (by norm_num)
    (by exact hstrict) L (by omega) (by omega)
  letI : Fintype J := inst
  let r:ℝ := p-μ
  let c:ℝ := r/5-1
  let α:ℝ := ((m-1:ℝ)*p-1)/(p-1)
  let H:ℝ := r*(p-5-1)/(p-1)*(m+1/5)
  have hr : 5<r := hstrict
  have hc' : 0<c := by dsimp [c]; linarith
  have hα : 0<α := by
    dsimp [α]
    apply div_pos _ (by linarith)
    nlinarith [mul_nonneg (show 0≤(m:ℝ)-3 by linarith) (show 0≤p-11 by linarith)]
  have hH : 0<H := by
    dsimp [H]
    apply mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    linarith
  have hδ : 0<c*α/(α+H) := by positivity
  exact ⟨J,inst,c*α/(α+H),hδ,⟨W⟩⟩

#print axioms mediumPrimeLaw
end WheelPuncturedLargePrime
