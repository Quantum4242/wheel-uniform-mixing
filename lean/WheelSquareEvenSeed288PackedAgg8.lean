import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals8 (a:Fin 18) : ℤ := ([5726, 4706, 4302, 4234, 4506, 5730, 5798, 4574, 4030, 5050, 4034, 4370, 5594, 4850, 4642, 4914, 5122, 3550]:List ℤ)[a.val]!
private theorem r8_0 : rawAgg 8 (lagTable 0)=vals8 0 := by decide +kernel
private theorem r8_1 : rawAgg 8 (lagTable 1)=vals8 1 := by decide +kernel
private theorem r8_2 : rawAgg 8 (lagTable 2)=vals8 2 := by decide +kernel
private theorem r8_3 : rawAgg 8 (lagTable 3)=vals8 3 := by decide +kernel
private theorem r8_4 : rawAgg 8 (lagTable 4)=vals8 4 := by decide +kernel
private theorem r8_5 : rawAgg 8 (lagTable 5)=vals8 5 := by decide +kernel
private theorem r8_6 : rawAgg 8 (lagTable 6)=vals8 6 := by decide +kernel
private theorem r8_7 : rawAgg 8 (lagTable 7)=vals8 7 := by decide +kernel
private theorem r8_8 : rawAgg 8 (lagTable 8)=vals8 8 := by decide +kernel
private theorem r8_9 : rawAgg 8 (lagTable 9)=vals8 9 := by decide +kernel
private theorem r8_10 : rawAgg 8 (lagTable 10)=vals8 10 := by decide +kernel
private theorem r8_11 : rawAgg 8 (lagTable 11)=vals8 11 := by decide +kernel
private theorem r8_12 : rawAgg 8 (lagTable 12)=vals8 12 := by decide +kernel
private theorem r8_13 : rawAgg 8 (lagTable 13)=vals8 13 := by decide +kernel
private theorem r8_14 : rawAgg 8 (lagTable 14)=vals8 14 := by decide +kernel
private theorem r8_15 : rawAgg 8 (lagTable 15)=vals8 15 := by decide +kernel
private theorem r8_16 : rawAgg 8 (lagTable 16)=vals8 16 := by decide +kernel
private theorem r8_17 : rawAgg 8 (lagTable 17)=vals8 17 := by decide +kernel
theorem raw8 (a:Fin 18) : rawAgg 8 (lagTable a)=vals8 a := by
  fin_cases a
  · exact r8_0
  · exact r8_1
  · exact r8_2
  · exact r8_3
  · exact r8_4
  · exact r8_5
  · exact r8_6
  · exact r8_7
  · exact r8_8
  · exact r8_9
  · exact r8_10
  · exact r8_11
  · exact r8_12
  · exact r8_13
  · exact r8_14
  · exact r8_15
  · exact r8_16
  · exact r8_17


theorem agg8 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 8 (lagTable a)=346675449060830211679807503211124125326833280 := by
  simp_rw [raw8]
  decide +kernel

theorem goal8 : aggregate 8 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346675449060830211679807503211124125326833280 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg8
#print axioms goal8
end WheelSquareEvenSeed288Packed
