import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals9 (a:Fin 18) : ℤ := ([7082, 4778, 5594, 3214, 3894, 5386, 4714, 5114, 5050, 4434, 4298, 6138, 3826, 5322, 5934, 4986, 4918, 5390]:List ℤ)[a.val]!
private theorem r9_0 : rawAgg 9 (lagTable 0)=vals9 0 := by decide +kernel
private theorem r9_1 : rawAgg 9 (lagTable 1)=vals9 1 := by decide +kernel
private theorem r9_2 : rawAgg 9 (lagTable 2)=vals9 2 := by decide +kernel
private theorem r9_3 : rawAgg 9 (lagTable 3)=vals9 3 := by decide +kernel
private theorem r9_4 : rawAgg 9 (lagTable 4)=vals9 4 := by decide +kernel
private theorem r9_5 : rawAgg 9 (lagTable 5)=vals9 5 := by decide +kernel
private theorem r9_6 : rawAgg 9 (lagTable 6)=vals9 6 := by decide +kernel
private theorem r9_7 : rawAgg 9 (lagTable 7)=vals9 7 := by decide +kernel
private theorem r9_8 : rawAgg 9 (lagTable 8)=vals9 8 := by decide +kernel
private theorem r9_9 : rawAgg 9 (lagTable 9)=vals9 9 := by decide +kernel
private theorem r9_10 : rawAgg 9 (lagTable 10)=vals9 10 := by decide +kernel
private theorem r9_11 : rawAgg 9 (lagTable 11)=vals9 11 := by decide +kernel
private theorem r9_12 : rawAgg 9 (lagTable 12)=vals9 12 := by decide +kernel
private theorem r9_13 : rawAgg 9 (lagTable 13)=vals9 13 := by decide +kernel
private theorem r9_14 : rawAgg 9 (lagTable 14)=vals9 14 := by decide +kernel
private theorem r9_15 : rawAgg 9 (lagTable 15)=vals9 15 := by decide +kernel
private theorem r9_16 : rawAgg 9 (lagTable 16)=vals9 16 := by decide +kernel
private theorem r9_17 : rawAgg 9 (lagTable 17)=vals9 17 := by decide +kernel
theorem raw9 (a:Fin 18) : rawAgg 9 (lagTable a)=vals9 a := by
  fin_cases a
  · exact r9_0
  · exact r9_1
  · exact r9_2
  · exact r9_3
  · exact r9_4
  · exact r9_5
  · exact r9_6
  · exact r9_7
  · exact r9_8
  · exact r9_9
  · exact r9_10
  · exact r9_11
  · exact r9_12
  · exact r9_13
  · exact r9_14
  · exact r9_15
  · exact r9_16
  · exact r9_17


theorem agg9 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 9 (lagTable a)=346690250177249890840079458616911832490975360 := by
  simp_rw [raw9]
  decide +kernel

theorem goal9 : aggregate 9 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346690250177249890840079458616911832490975360 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg9
#print axioms goal9
end WheelSquareEvenSeed288Packed
