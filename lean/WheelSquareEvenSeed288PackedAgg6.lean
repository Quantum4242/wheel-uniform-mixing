import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals6 (a:Fin 18) : ℤ := ([7358, 5458, 6274, 3962, 4846, 3886, 4642, 4098, 3622, 4982, 3282, 7158, 5054, 5526, 4778, 5602, 5466, 5390]:List ℤ)[a.val]!
private theorem r6_0 : rawAgg 6 (lagTable 0)=vals6 0 := by decide +kernel
private theorem r6_1 : rawAgg 6 (lagTable 1)=vals6 1 := by decide +kernel
private theorem r6_2 : rawAgg 6 (lagTable 2)=vals6 2 := by decide +kernel
private theorem r6_3 : rawAgg 6 (lagTable 3)=vals6 3 := by decide +kernel
private theorem r6_4 : rawAgg 6 (lagTable 4)=vals6 4 := by decide +kernel
private theorem r6_5 : rawAgg 6 (lagTable 5)=vals6 5 := by decide +kernel
private theorem r6_6 : rawAgg 6 (lagTable 6)=vals6 6 := by decide +kernel
private theorem r6_7 : rawAgg 6 (lagTable 7)=vals6 7 := by decide +kernel
private theorem r6_8 : rawAgg 6 (lagTable 8)=vals6 8 := by decide +kernel
private theorem r6_9 : rawAgg 6 (lagTable 9)=vals6 9 := by decide +kernel
private theorem r6_10 : rawAgg 6 (lagTable 10)=vals6 10 := by decide +kernel
private theorem r6_11 : rawAgg 6 (lagTable 11)=vals6 11 := by decide +kernel
private theorem r6_12 : rawAgg 6 (lagTable 12)=vals6 12 := by decide +kernel
private theorem r6_13 : rawAgg 6 (lagTable 13)=vals6 13 := by decide +kernel
private theorem r6_14 : rawAgg 6 (lagTable 14)=vals6 14 := by decide +kernel
private theorem r6_15 : rawAgg 6 (lagTable 15)=vals6 15 := by decide +kernel
private theorem r6_16 : rawAgg 6 (lagTable 16)=vals6 16 := by decide +kernel
private theorem r6_17 : rawAgg 6 (lagTable 17)=vals6 17 := by decide +kernel
theorem raw6 (a:Fin 18) : rawAgg 6 (lagTable a)=vals6 a := by
  fin_cases a
  · exact r6_0
  · exact r6_1
  · exact r6_2
  · exact r6_3
  · exact r6_4
  · exact r6_5
  · exact r6_6
  · exact r6_7
  · exact r6_8
  · exact r6_9
  · exact r6_10
  · exact r6_11
  · exact r6_12
  · exact r6_13
  · exact r6_14
  · exact r6_15
  · exact r6_16
  · exact r6_17


theorem agg6 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 6 (lagTable a)=346666568390978404183644329967651501028348032 := by
  simp_rw [raw6]
  decide +kernel

theorem goal6 : aggregate 6 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346666568390978404183644329967651501028348032 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg6
#print axioms goal6
end WheelSquareEvenSeed288Packed
