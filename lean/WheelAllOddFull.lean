import WheelAllOdd
import WheelThree

noncomputable section
namespace WheelAllOddFull
open scoped BigOperators
open WheelOddFamilies

theorem wheel3_late (B:ℝ) (hB:0≤B) : lateLaw 3 B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B/Real.pi)
  let t := Real.pi/4+k*Real.pi/2
  have ht : B<t := by
    have h := (div_lt_iff₀ Real.pi_pos).mp hk
    dsimp [t]
    linarith [Real.pi_pos]
  have hcos : Real.cos (4*t)= -1 := by
    rw [show 4*t=Real.pi+k*(2*Real.pi) by dsimp [t]; ring,Real.cos_add_nat_mul_two_pi,Real.cos_pi]
  refine ⟨Unit,inferInstance,fun _=>t,fun _=>1,by decide,fun _ _ _=>Subsingleton.elim _ _,
    fun _=>ht,fun _=>one_pos,by simp,?_⟩
  intro i j
  norm_num
  exact WheelThree.wheel3_uniform_at t hcos i j

/-- All odd wheel rims, with actual late finite laws and the common
support bound. This is the complete odd branch of the classification. -/
theorem all_odd {n:ℕ} [NeZero n] (hn:3≤n) (ho:Odd n) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases h3:n=3
  · exact (lateLaw_congr h3 B).mpr (wheel3_late B hB)
  · exact WheelAllOdd.all_odd (by obtain ⟨k,hk⟩:=ho; omega) ho B hB

#print axioms wheel3_late
#print axioms all_odd
end WheelAllOddFull
