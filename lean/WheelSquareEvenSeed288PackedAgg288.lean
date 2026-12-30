import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals288 (a:Fin 18) : ℤ := ([4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880, 4880]:List ℤ)[a.val]!
theorem raw288 : ∀ a:Fin 18,rawAgg 288 (lagTable a)=vals288 a := by decide +kernel

theorem agg288 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 288 (lagTable a)=346701351014564650210283425171252612864081920 := by
  simp_rw [raw288]
  decide +kernel

theorem goal288 : aggregate 288 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346701351014564650210283425171252612864081920 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg288
#print axioms goal288
end WheelSquareEvenSeed288Packed
