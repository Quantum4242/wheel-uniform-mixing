import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals2 (a:Fin 18) : ℤ := ([6614, 4094, 4978, 4778, 4578, 4026, 5254, 4306, 4166, 5122, 4034, 5322, 6062, 6202, 5590, 5398, 5058, 4642]:List ℤ)[a.val]!
theorem raw2 : ∀ a:Fin 18,rawAgg 2 (lagTable a)=vals2 a := by decide +kernel

theorem agg2 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 2 (lagTable a)=346595523032163944214338944019870506640466048 := by
  simp_rw [raw2]
  decide +kernel

theorem goal2 : aggregate 2 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346595523032163944214338944019870506640466048 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg2
#print axioms goal2
end WheelSquareEvenSeed288Packed
