import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals24 (a:Fin 18) : ℤ := ([5594, 4642, 4982, 4506, 4302, 4642, 5730, 4302, 5322, 4506, 4030, 4914, 5050, 4918, 4166, 4982, 4986, 5050]:List ℤ)[a.val]!
theorem raw24 : ∀ a:Fin 18,rawAgg 24 (lagTable a)=vals24 a := by decide +kernel

theorem agg24 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 24 (lagTable a)=346693210400533826672133849698069373923803776 := by
  simp_rw [raw24]
  decide +kernel

theorem goal24 : aggregate 24 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346693210400533826672133849698069373923803776 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg24
#print axioms goal24
end WheelSquareEvenSeed288Packed
