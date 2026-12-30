import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals32 (a:Fin 18) : ℤ := ([4744, 4744, 4676, 5560, 5016, 4948, 4744, 4404, 4268, 5220, 4612, 4880, 5628, 3996, 3996, 4540, 5424, 5080]:List ℤ)[a.val]!
private theorem r32_0 : rawAgg 32 (lagTable 0)=vals32 0 := by decide +kernel
private theorem r32_1 : rawAgg 32 (lagTable 1)=vals32 1 := by decide +kernel
private theorem r32_2 : rawAgg 32 (lagTable 2)=vals32 2 := by decide +kernel
private theorem r32_3 : rawAgg 32 (lagTable 3)=vals32 3 := by decide +kernel
private theorem r32_4 : rawAgg 32 (lagTable 4)=vals32 4 := by decide +kernel
private theorem r32_5 : rawAgg 32 (lagTable 5)=vals32 5 := by decide +kernel
private theorem r32_6 : rawAgg 32 (lagTable 6)=vals32 6 := by decide +kernel
private theorem r32_7 : rawAgg 32 (lagTable 7)=vals32 7 := by decide +kernel
private theorem r32_8 : rawAgg 32 (lagTable 8)=vals32 8 := by decide +kernel
private theorem r32_9 : rawAgg 32 (lagTable 9)=vals32 9 := by decide +kernel
private theorem r32_10 : rawAgg 32 (lagTable 10)=vals32 10 := by decide +kernel
private theorem r32_11 : rawAgg 32 (lagTable 11)=vals32 11 := by decide +kernel
private theorem r32_12 : rawAgg 32 (lagTable 12)=vals32 12 := by decide +kernel
private theorem r32_13 : rawAgg 32 (lagTable 13)=vals32 13 := by decide +kernel
private theorem r32_14 : rawAgg 32 (lagTable 14)=vals32 14 := by decide +kernel
private theorem r32_15 : rawAgg 32 (lagTable 15)=vals32 15 := by decide +kernel
private theorem r32_16 : rawAgg 32 (lagTable 16)=vals32 16 := by decide +kernel
private theorem r32_17 : rawAgg 32 (lagTable 17)=vals32 17 := by decide +kernel
theorem raw32 (a:Fin 18) : rawAgg 32 (lagTable a)=vals32 a := by
  fin_cases a
  · exact r32_0
  · exact r32_1
  · exact r32_2
  · exact r32_3
  · exact r32_4
  · exact r32_5
  · exact r32_6
  · exact r32_7
  · exact r32_8
  · exact r32_9
  · exact r32_10
  · exact r32_11
  · exact r32_12
  · exact r32_13
  · exact r32_14
  · exact r32_15
  · exact r32_16
  · exact r32_17


theorem agg32 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 32 (lagTable a)=346695430567996778546174643008937529998425088 := by
  simp_rw [raw32]
  decide +kernel

theorem goal32 : aggregate 32 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346695430567996778546174643008937529998425088 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg32
#print axioms goal32
end WheelSquareEvenSeed288Packed
