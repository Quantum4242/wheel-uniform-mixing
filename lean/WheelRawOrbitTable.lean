import WheelSquareSeedOrbit
import CyclePilotCorePackedRaw

namespace WheelRawOrbitTable
open Finset CyclePilotCoreMargin CyclePilotCorePacked
variable {n:ℕ} [NeZero n] {A:Type} [Fintype A]

def rawAgg (v:ℕ) (F:ZMod n→ℤ) : ℤ :=
  lsum n (fun h=>if v∣h.gcd n then F (h:ZMod n) else 0)

theorem rawAgg_eq (v:ℕ) (F:ZMod n→ℤ) : rawAgg v F=aggregate v F := by
  unfold rawAgg aggregate
  rw [←sum_zmod_raw n]
  simp only [ZMod.natCast_zmod_val]

theorem weightedAgg (v:ℕ) (F:A→ZMod n→ℤ) (w:A→ℕ) :
    aggregate v (fun d=>∑ a,(w a:ℤ)*F a d)=∑ a,(w a:ℤ)*rawAgg v (F a) := by
  simp_rw [rawAgg_eq]
  unfold aggregate
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp_all

#print axioms weightedAgg
end WheelRawOrbitTable
