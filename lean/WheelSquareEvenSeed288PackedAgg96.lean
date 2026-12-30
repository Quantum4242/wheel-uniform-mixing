import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals96 (a:Fin 18) : ℤ := ([4812, 4540, 4948, 5220, 4948, 4948, 4948, 4812, 4812, 4676, 4540, 4676, 5424, 4676, 4404, 4812, 5084, 5152]:List ℤ)[a.val]!
private theorem r96_0 : rawAgg 96 (lagTable 0)=vals96 0 := by decide +kernel
private theorem r96_1 : rawAgg 96 (lagTable 1)=vals96 1 := by decide +kernel
private theorem r96_2 : rawAgg 96 (lagTable 2)=vals96 2 := by decide +kernel
private theorem r96_3 : rawAgg 96 (lagTable 3)=vals96 3 := by decide +kernel
private theorem r96_4 : rawAgg 96 (lagTable 4)=vals96 4 := by decide +kernel
private theorem r96_5 : rawAgg 96 (lagTable 5)=vals96 5 := by decide +kernel
private theorem r96_6 : rawAgg 96 (lagTable 6)=vals96 6 := by decide +kernel
private theorem r96_7 : rawAgg 96 (lagTable 7)=vals96 7 := by decide +kernel
private theorem r96_8 : rawAgg 96 (lagTable 8)=vals96 8 := by decide +kernel
private theorem r96_9 : rawAgg 96 (lagTable 9)=vals96 9 := by decide +kernel
private theorem r96_10 : rawAgg 96 (lagTable 10)=vals96 10 := by decide +kernel
private theorem r96_11 : rawAgg 96 (lagTable 11)=vals96 11 := by decide +kernel
private theorem r96_12 : rawAgg 96 (lagTable 12)=vals96 12 := by decide +kernel
private theorem r96_13 : rawAgg 96 (lagTable 13)=vals96 13 := by decide +kernel
private theorem r96_14 : rawAgg 96 (lagTable 14)=vals96 14 := by decide +kernel
private theorem r96_15 : rawAgg 96 (lagTable 15)=vals96 15 := by decide +kernel
private theorem r96_16 : rawAgg 96 (lagTable 16)=vals96 16 := by decide +kernel
private theorem r96_17 : rawAgg 96 (lagTable 17)=vals96 17 := by decide +kernel
theorem raw96 (a:Fin 18) : rawAgg 96 (lagTable a)=vals96 a := by
  fin_cases a
  · exact r96_0
  · exact r96_1
  · exact r96_2
  · exact r96_3
  · exact r96_4
  · exact r96_5
  · exact r96_6
  · exact r96_7
  · exact r96_8
  · exact r96_9
  · exact r96_10
  · exact r96_11
  · exact r96_12
  · exact r96_13
  · exact r96_14
  · exact r96_15
  · exact r96_16
  · exact r96_17


theorem agg96 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 96 (lagTable a)=346699870902922682294256229630673842147667712 := by
  simp_rw [raw96]
  decide +kernel

theorem goal96 : aggregate 96 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346699870902922682294256229630673842147667712 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg96
#print axioms goal96
end WheelSquareEvenSeed288Packed
