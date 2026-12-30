import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals4 (a:Fin 18) : ℤ := ([6678, 4574, 3826, 5254, 4234, 5314, 5998, 4442, 4846, 4506, 4442, 4506, 5662, 5666, 4978, 5594, 4098, 4030]:List ℤ)[a.val]!
private theorem r4_0 : rawAgg 4 (lagTable 0)=vals4 0 := by decide +kernel
private theorem r4_1 : rawAgg 4 (lagTable 1)=vals4 1 := by decide +kernel
private theorem r4_2 : rawAgg 4 (lagTable 2)=vals4 2 := by decide +kernel
private theorem r4_3 : rawAgg 4 (lagTable 3)=vals4 3 := by decide +kernel
private theorem r4_4 : rawAgg 4 (lagTable 4)=vals4 4 := by decide +kernel
private theorem r4_5 : rawAgg 4 (lagTable 5)=vals4 5 := by decide +kernel
private theorem r4_6 : rawAgg 4 (lagTable 6)=vals4 6 := by decide +kernel
private theorem r4_7 : rawAgg 4 (lagTable 7)=vals4 7 := by decide +kernel
private theorem r4_8 : rawAgg 4 (lagTable 8)=vals4 8 := by decide +kernel
private theorem r4_9 : rawAgg 4 (lagTable 9)=vals4 9 := by decide +kernel
private theorem r4_10 : rawAgg 4 (lagTable 10)=vals4 10 := by decide +kernel
private theorem r4_11 : rawAgg 4 (lagTable 11)=vals4 11 := by decide +kernel
private theorem r4_12 : rawAgg 4 (lagTable 12)=vals4 12 := by decide +kernel
private theorem r4_13 : rawAgg 4 (lagTable 13)=vals4 13 := by decide +kernel
private theorem r4_14 : rawAgg 4 (lagTable 14)=vals4 14 := by decide +kernel
private theorem r4_15 : rawAgg 4 (lagTable 15)=vals4 15 := by decide +kernel
private theorem r4_16 : rawAgg 4 (lagTable 16)=vals4 16 := by decide +kernel
private theorem r4_17 : rawAgg 4 (lagTable 17)=vals4 17 := by decide +kernel
theorem raw4 (a:Fin 18) : rawAgg 4 (lagTable a)=vals4 a := by
  fin_cases a
  · exact r4_0
  · exact r4_1
  · exact r4_2
  · exact r4_3
  · exact r4_4
  · exact r4_5
  · exact r4_6
  · exact r4_7
  · exact r4_8
  · exact r4_9
  · exact r4_10
  · exact r4_11
  · exact r4_12
  · exact r4_13
  · exact r4_14
  · exact r4_15
  · exact r4_16
  · exact r4_17


theorem agg4 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 4 (lagTable a)=346648807051274789191317983480706252431377536 := by
  simp_rw [raw4]
  decide +kernel

theorem goal4 : aggregate 4 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346648807051274789191317983480706252431377536 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg4
#print axioms goal4
end WheelSquareEvenSeed288Packed
