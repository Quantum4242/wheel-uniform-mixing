import WheelPuncturedLargePrime
import WheelPuncturedExcessLiftGeneral
import CyclePilotRadicalArithmetic

noncomputable section
namespace WheelPuncturedReduction
open WheelPuncturedLargePrime WheelPuncturedExcess WheelPuncturedLaw
open CyclePilotRadical
variable {m:ℕ} [NeZero m]

theorem HasPuncture_congr {n:ℕ} [NeZero n] (h:m=n) :
    HasPuncture m ↔ HasPuncture n := by subst n; rfl

/-- Arbitrary positive margin on the squarefree radical suffices
for every odd larger excess. The constant is retargeted only once. -/
theorem of_radical (ho:Odd m) (hm:1<m) (he:7≤excess m)
    (H:HasPuncture (radical m)) : HasPuncture m := by
  let E:=excess m
  let R:=radical m
  have hEq : E*R=m := excess_mul_radical m
  letI : NeZero E := ⟨by dsimp [E]; omega⟩
  letI : NeZero (E*R) := ⟨by rw [hEq]; exact NeZero.ne m⟩
  letI : NeZero (2*R) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne R)⟩
  obtain ⟨J,inst,δ,hδ,⟨L⟩⟩:=H
  letI : Fintype J := inst
  let ε := min δ (1/2:ℝ)
  have hε : 0<ε := lt_min hδ (by norm_num)
  have hε1 : ε≤1/2 := min_le_right _ _
  have hεδ : ε≤δ := min_le_left _ _
  obtain ⟨k,⟨A⟩⟩:=retarget L (radical_odd ho) hδ.le ε hε.le hεδ
  have hcover : ∀ p:ℕ,p.Prime→p∣E*R→p∣R := by
    intro p hp hd
    rw [hEq] at hd
    exact radical_prime_cover (NeZero.ne m) hp hd
  obtain ⟨I,instI,⟨W⟩⟩:=excess_punctured_general (M:=E) (N:=R)
    (excess_odd ho) (radical_odd ho) (radical_gt_one hm) (radical_squarefree m)
    hcover he hε.le hε1 A
  apply (HasPuncture_congr hEq).mp
  exact ⟨I,instI,ε,hε,⟨W⟩⟩

#print axioms of_radical
end WheelPuncturedReduction
