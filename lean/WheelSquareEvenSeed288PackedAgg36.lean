import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals36 (a:Fin 18) : ℤ := ([5590, 5458, 4574, 3894, 4370, 5046, 4982, 5390, 5458, 4914, 4710, 4914, 4438, 4710, 4710, 4846, 4846, 4710]:List ℤ)[a.val]!
private theorem r36_0 : rawAgg 36 (lagTable 0)=vals36 0 := by decide +kernel
private theorem r36_1 : rawAgg 36 (lagTable 1)=vals36 1 := by decide +kernel
private theorem r36_2 : rawAgg 36 (lagTable 2)=vals36 2 := by decide +kernel
private theorem r36_3 : rawAgg 36 (lagTable 3)=vals36 3 := by decide +kernel
private theorem r36_4 : rawAgg 36 (lagTable 4)=vals36 4 := by decide +kernel
private theorem r36_5 : rawAgg 36 (lagTable 5)=vals36 5 := by decide +kernel
private theorem r36_6 : rawAgg 36 (lagTable 6)=vals36 6 := by decide +kernel
private theorem r36_7 : rawAgg 36 (lagTable 7)=vals36 7 := by decide +kernel
private theorem r36_8 : rawAgg 36 (lagTable 8)=vals36 8 := by decide +kernel
private theorem r36_9 : rawAgg 36 (lagTable 9)=vals36 9 := by decide +kernel
private theorem r36_10 : rawAgg 36 (lagTable 10)=vals36 10 := by decide +kernel
private theorem r36_11 : rawAgg 36 (lagTable 11)=vals36 11 := by decide +kernel
private theorem r36_12 : rawAgg 36 (lagTable 12)=vals36 12 := by decide +kernel
private theorem r36_13 : rawAgg 36 (lagTable 13)=vals36 13 := by decide +kernel
private theorem r36_14 : rawAgg 36 (lagTable 14)=vals36 14 := by decide +kernel
private theorem r36_15 : rawAgg 36 (lagTable 15)=vals36 15 := by decide +kernel
private theorem r36_16 : rawAgg 36 (lagTable 16)=vals36 16 := by decide +kernel
private theorem r36_17 : rawAgg 36 (lagTable 17)=vals36 17 := by decide +kernel
theorem raw36 (a:Fin 18) : rawAgg 36 (lagTable a)=vals36 a := by
  fin_cases a
  · exact r36_0
  · exact r36_1
  · exact r36_2
  · exact r36_3
  · exact r36_4
  · exact r36_5
  · exact r36_6
  · exact r36_7
  · exact r36_8
  · exact r36_9
  · exact r36_10
  · exact r36_11
  · exact r36_12
  · exact r36_13
  · exact r36_14
  · exact r36_15
  · exact r36_16
  · exact r36_17


theorem agg36 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 36 (lagTable a)=346696170623817762504188240779226915356632192 := by
  simp_rw [raw36]
  decide +kernel

theorem goal36 : aggregate 36 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346696170623817762504188240779226915356632192 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg36
#print axioms goal36
end WheelSquareEvenSeed288Packed
