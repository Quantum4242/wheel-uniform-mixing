import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals3 (a:Fin 18) : ℤ := ([9734, 4510, 7974, 4162, 4982, 2934, 4170, 3550, 3622, 5390, 3074, 7630, 5462, 6342, 4842, 5602, 5262, 2394]:List ℤ)[a.val]!
theorem raw3 : ∀ a:Fin 18,rawAgg 3 (lagTable a)=vals3 a := by decide +kernel

theorem agg3 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 3 (lagTable a)=346666568390978404183644329967651501028348032 := by
  simp_rw [raw3]
  decide +kernel

theorem goal3 : aggregate 3 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346666568390978404183644329967651501028348032 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg3
#print axioms goal3
end WheelSquareEvenSeed288Packed
