import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals16 (a:Fin 18) : ℤ := ([5250, 4642, 4710, 4982, 5186, 5186, 5050, 4506, 4234, 5526, 4238, 4166, 5662, 3690, 4846, 4710, 5118, 5114]:List ℤ)[a.val]!
theorem raw16 : ∀ a:Fin 18,rawAgg 16 (lagTable a)=vals16 a := by decide +kernel

theorem agg16 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 16 (lagTable a)=346688770065607922924052263076333061774561152 := by
  simp_rw [raw16]
  decide +kernel

theorem goal16 : aggregate 16 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346688770065607922924052263076333061774561152 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg16
#print axioms goal16
end WheelSquareEvenSeed288Packed
