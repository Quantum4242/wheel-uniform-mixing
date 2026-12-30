import WheelPuncturedPrimeStep
import WheelPuncturedLaw

noncomputable section
namespace WheelPuncturedLargePrime
open scoped BigOperators
open Finset CyclePilotCoreFiniteRetarget WheelPuncturedPrimeStep WheelOddFamilies WheelPuncturedLaw

def HasPuncture (m:ℕ) [NeZero m] : Prop :=
  ∃ (J:Type) (_:Fintype J) (δ:ℝ),0<δ ∧ Nonempty (WheelPuncturedLaw.Law m J δ)

/-- A margin of one ninth on the odd base, already provided by the
cycle construction, suffices to finish any new prime p ≥ 19. No
prime-threshold schedule is needed for the final introduction. -/
theorem largePrimeLaw {m p:ℕ} [NeZero m] [NeZero (2*m)] [NeZero p]
    [NeZero (m*p)] [NeZero (2*(m*p))] {A:Type} [Fintype A]
    (L:FiniteMarginLaw m A (1/9) ∅)
    (hm:3≤m) (ho:Odd m) (hp:p.Prime) (hp19:19≤p) (hc:m.Coprime p)
    : HasPuncture (m*p) := by
  obtain ⟨h,rfl⟩ := hp.odd_of_ne_two (by omega)
  letI : Fact (Nat.Prime (2*h+1)) := ⟨hp⟩
  let p:ℝ := 2*h+1
  have hpR : (19:ℝ)≤p := by dsimp [p]; exact_mod_cast hp19
  have hmR : (3:ℝ)≤m := by exact_mod_cast hm
  let μ : ℝ := (9*p-(2*(4:ℝ)+1)*(2*(4:ℝ)+3))/(p-(2*(4:ℝ)+1)-(2*(4:ℝ)+3)+9)
  have hmean : μ=9 := by
    dsimp [μ]
    have hn : p-(2*(4:ℝ)+1)-(2*(4:ℝ)+3)+9≠0 := by linarith
    field_simp
    ring
  have hstrict : (9:ℝ)<p-μ := by rw [hmean]; linarith
  obtain ⟨J,inst,⟨W⟩⟩ := adjacent_punctured_step (m:=m) h 4 (by omega) ho hc
    (by decide) (by omega) 9 (by norm_num) (by norm_num)
    (by exact hstrict) L (by omega) (by omega)
  letI : Fintype J := inst
  let r:ℝ := p-μ
  let c:ℝ := r/9-1
  let α:ℝ := ((m-1:ℝ)*p-1)/(p-1)
  let H:ℝ := r*(p-9-1)/(p-1)*(m+1/9)
  have hr : 9<r := hstrict
  have hc' : 0<c := by dsimp [c]; linarith
  have hα : 0<α := by
    dsimp [α]
    apply div_pos _ (by linarith)
    nlinarith [mul_nonneg (show 0≤(m:ℝ)-3 by linarith) (show 0≤p-19 by linarith)]
  have hH : 0<H := by
    dsimp [H]
    apply mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    linarith
  have hδ : 0<c*α/(α+H) := by positivity
  exact ⟨J,inst,c*α/(α+H),hδ,⟨W⟩⟩

theorem HasPuncture.physical {m:ℕ} [NeZero m] [NeZero (2*m)] (H:HasPuncture m)
    (hm:3≤m) (ho:Odd m) (B:ℝ) (hB:0≤B) : lateLaw (2*m) B := by
  obtain ⟨J,inst,δ,hδ,⟨L⟩⟩:=H
  letI : Fintype J := inst
  exact L.physical hm ho hδ B hB

#print axioms largePrimeLaw
#print axioms HasPuncture.physical
end WheelPuncturedLargePrime
