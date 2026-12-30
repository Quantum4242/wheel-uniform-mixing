import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals48 (a:Fin 18) : ℤ := ([5118, 4574, 5050, 5390, 4778, 4710, 4982, 4914, 4982, 4778, 4370, 4574, 5390, 4574, 4506, 5186, 4914, 5390]:List ℤ)[a.val]!
private theorem r48_0 : rawAgg 48 (lagTable 0)=vals48 0 := by decide +kernel
private theorem r48_1 : rawAgg 48 (lagTable 1)=vals48 1 := by decide +kernel
private theorem r48_2 : rawAgg 48 (lagTable 2)=vals48 2 := by decide +kernel
private theorem r48_3 : rawAgg 48 (lagTable 3)=vals48 3 := by decide +kernel
private theorem r48_4 : rawAgg 48 (lagTable 4)=vals48 4 := by decide +kernel
private theorem r48_5 : rawAgg 48 (lagTable 5)=vals48 5 := by decide +kernel
private theorem r48_6 : rawAgg 48 (lagTable 6)=vals48 6 := by decide +kernel
private theorem r48_7 : rawAgg 48 (lagTable 7)=vals48 7 := by decide +kernel
private theorem r48_8 : rawAgg 48 (lagTable 8)=vals48 8 := by decide +kernel
private theorem r48_9 : rawAgg 48 (lagTable 9)=vals48 9 := by decide +kernel
private theorem r48_10 : rawAgg 48 (lagTable 10)=vals48 10 := by decide +kernel
private theorem r48_11 : rawAgg 48 (lagTable 11)=vals48 11 := by decide +kernel
private theorem r48_12 : rawAgg 48 (lagTable 12)=vals48 12 := by decide +kernel
private theorem r48_13 : rawAgg 48 (lagTable 13)=vals48 13 := by decide +kernel
private theorem r48_14 : rawAgg 48 (lagTable 14)=vals48 14 := by decide +kernel
private theorem r48_15 : rawAgg 48 (lagTable 15)=vals48 15 := by decide +kernel
private theorem r48_16 : rawAgg 48 (lagTable 16)=vals48 16 := by decide +kernel
private theorem r48_17 : rawAgg 48 (lagTable 17)=vals48 17 := by decide +kernel
theorem raw48 (a:Fin 18) : rawAgg 48 (lagTable a)=vals48 a := by
  fin_cases a
  · exact r48_0
  · exact r48_1
  · exact r48_2
  · exact r48_3
  · exact r48_4
  · exact r48_5
  · exact r48_6
  · exact r48_7
  · exact r48_8
  · exact r48_9
  · exact r48_10
  · exact r48_11
  · exact r48_12
  · exact r48_13
  · exact r48_14
  · exact r48_15
  · exact r48_16
  · exact r48_17


theorem agg48 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 48 (lagTable a)=346697650735459730420215436319805686073046400 := by
  simp_rw [raw48]
  decide +kernel

theorem goal48 : aggregate 48 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346697650735459730420215436319805686073046400 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg48
#print axioms goal48
end WheelSquareEvenSeed288Packed
