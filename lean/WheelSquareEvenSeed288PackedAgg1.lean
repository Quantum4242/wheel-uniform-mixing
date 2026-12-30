import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals1 (a:Fin 18) : ℤ := ([6962, 2594, 4094, 3346, 5466, 2730, 4102, 3962, 4642, 4854, 3478, 6746, 3822, 4910, 6334, 6690, 5406, 2734]:List ℤ)[a.val]!
private theorem r1_0 : rawAgg 1 (lagTable 0)=vals1 0 := by decide +kernel
private theorem r1_1 : rawAgg 1 (lagTable 1)=vals1 1 := by decide +kernel
private theorem r1_2 : rawAgg 1 (lagTable 2)=vals1 2 := by decide +kernel
private theorem r1_3 : rawAgg 1 (lagTable 3)=vals1 3 := by decide +kernel
private theorem r1_4 : rawAgg 1 (lagTable 4)=vals1 4 := by decide +kernel
private theorem r1_5 : rawAgg 1 (lagTable 5)=vals1 5 := by decide +kernel
private theorem r1_6 : rawAgg 1 (lagTable 6)=vals1 6 := by decide +kernel
private theorem r1_7 : rawAgg 1 (lagTable 7)=vals1 7 := by decide +kernel
private theorem r1_8 : rawAgg 1 (lagTable 8)=vals1 8 := by decide +kernel
private theorem r1_9 : rawAgg 1 (lagTable 9)=vals1 9 := by decide +kernel
private theorem r1_10 : rawAgg 1 (lagTable 10)=vals1 10 := by decide +kernel
private theorem r1_11 : rawAgg 1 (lagTable 11)=vals1 11 := by decide +kernel
private theorem r1_12 : rawAgg 1 (lagTable 12)=vals1 12 := by decide +kernel
private theorem r1_13 : rawAgg 1 (lagTable 13)=vals1 13 := by decide +kernel
private theorem r1_14 : rawAgg 1 (lagTable 14)=vals1 14 := by decide +kernel
private theorem r1_15 : rawAgg 1 (lagTable 15)=vals1 15 := by decide +kernel
private theorem r1_16 : rawAgg 1 (lagTable 16)=vals1 16 := by decide +kernel
private theorem r1_17 : rawAgg 1 (lagTable 17)=vals1 17 := by decide +kernel
theorem raw1 (a:Fin 18) : rawAgg 1 (lagTable a)=vals1 a := by
  fin_cases a
  · exact r1_0
  · exact r1_1
  · exact r1_2
  · exact r1_3
  · exact r1_4
  · exact r1_5
  · exact r1_6
  · exact r1_7
  · exact r1_8
  · exact r1_9
  · exact r1_10
  · exact r1_11
  · exact r1_12
  · exact r1_13
  · exact r1_14
  · exact r1_15
  · exact r1_16
  · exact r1_17


theorem agg1 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 1 (lagTable a)=346595523032163944214338944019870506640466048 := by
  simp_rw [raw1]
  decide +kernel

theorem goal1 : aggregate 1 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346595523032163944214338944019870506640466048 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg1
#print axioms goal1
end WheelSquareEvenSeed288Packed
