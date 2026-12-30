import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals144 (a:Fin 18) : ℤ := ([4982, 4982, 4914, 4982, 4778, 4710, 4982, 5050, 5118, 4914, 4642, 4846, 4778, 4846, 4914, 5050, 4778, 4914]:List ℤ)[a.val]!
theorem raw144 : ∀ a:Fin 18,rawAgg 144 (lagTable a)=vals144 a := by decide +kernel

theorem agg144 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 144 (lagTable a)=346700610958743666252269827400963227505874816 := by
  simp_rw [raw144]
  decide +kernel

theorem goal144 : aggregate 144 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346700610958743666252269827400963227505874816 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg144
#print axioms goal144
end WheelSquareEvenSeed288Packed
