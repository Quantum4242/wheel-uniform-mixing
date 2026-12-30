import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals18 (a:Fin 18) : ℤ := ([6134, 5594, 5322, 3486, 4574, 5454, 4846, 4982, 5186, 4438, 4234, 5594, 3826, 4642, 5254, 4850, 4850, 5526]:List ℤ)[a.val]!
theorem raw18 : ∀ a:Fin 18,rawAgg 18 (lagTable a)=vals18 a := by decide +kernel

theorem agg18 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 18 (lagTable a)=346690250177249890840079458616911832490975360 := by
  simp_rw [raw18]
  decide +kernel

theorem goal18 : aggregate 18 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346690250177249890840079458616911832490975360 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg18
#print axioms goal18
end WheelSquareEvenSeed288Packed
