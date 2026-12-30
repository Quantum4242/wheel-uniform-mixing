import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals72 (a:Fin 18) : ℤ := ([5322, 5186, 4982, 4506, 4574, 4642, 5186, 5118, 5322, 4982, 4302, 4914, 4574, 5050, 4846, 4710, 4982, 4710]:List ℤ)[a.val]!
private theorem r72_0 : rawAgg 72 (lagTable 0)=vals72 0 := by decide +kernel
private theorem r72_1 : rawAgg 72 (lagTable 1)=vals72 1 := by decide +kernel
private theorem r72_2 : rawAgg 72 (lagTable 2)=vals72 2 := by decide +kernel
private theorem r72_3 : rawAgg 72 (lagTable 3)=vals72 3 := by decide +kernel
private theorem r72_4 : rawAgg 72 (lagTable 4)=vals72 4 := by decide +kernel
private theorem r72_5 : rawAgg 72 (lagTable 5)=vals72 5 := by decide +kernel
private theorem r72_6 : rawAgg 72 (lagTable 6)=vals72 6 := by decide +kernel
private theorem r72_7 : rawAgg 72 (lagTable 7)=vals72 7 := by decide +kernel
private theorem r72_8 : rawAgg 72 (lagTable 8)=vals72 8 := by decide +kernel
private theorem r72_9 : rawAgg 72 (lagTable 9)=vals72 9 := by decide +kernel
private theorem r72_10 : rawAgg 72 (lagTable 10)=vals72 10 := by decide +kernel
private theorem r72_11 : rawAgg 72 (lagTable 11)=vals72 11 := by decide +kernel
private theorem r72_12 : rawAgg 72 (lagTable 12)=vals72 12 := by decide +kernel
private theorem r72_13 : rawAgg 72 (lagTable 13)=vals72 13 := by decide +kernel
private theorem r72_14 : rawAgg 72 (lagTable 14)=vals72 14 := by decide +kernel
private theorem r72_15 : rawAgg 72 (lagTable 15)=vals72 15 := by decide +kernel
private theorem r72_16 : rawAgg 72 (lagTable 16)=vals72 16 := by decide +kernel
private theorem r72_17 : rawAgg 72 (lagTable 17)=vals72 17 := by decide +kernel
theorem raw72 (a:Fin 18) : rawAgg 72 (lagTable a)=vals72 a := by
  fin_cases a
  · exact r72_0
  · exact r72_1
  · exact r72_2
  · exact r72_3
  · exact r72_4
  · exact r72_5
  · exact r72_6
  · exact r72_7
  · exact r72_8
  · exact r72_9
  · exact r72_10
  · exact r72_11
  · exact r72_12
  · exact r72_13
  · exact r72_14
  · exact r72_15
  · exact r72_16
  · exact r72_17


theorem agg72 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 72 (lagTable a)=346699130847101698336242631860384456789460608 := by
  simp_rw [raw72]
  decide +kernel

theorem goal72 : aggregate 72 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346699130847101698336242631860384456789460608 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg72
#print axioms goal72
end WheelSquareEvenSeed288Packed
