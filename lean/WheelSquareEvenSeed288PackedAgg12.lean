import WheelSquareEvenSeed288PackedData
import WheelRawOrbitTable
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelRawOrbitTable CyclePilotCoreMargin
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def vals12 (a:Fin 18) : ℤ := ([6542, 5054, 4778, 4302, 4098, 4294, 5522, 4302, 5458, 4778, 3758, 5118, 5122, 4986, 4098, 5866, 4714, 4438]:List ℤ)[a.val]!
theorem raw12 : ∀ a:Fin 18,rawAgg 12 (lagTable a)=vals12 a := by decide +kernel

theorem agg12 :
    96*∑ a:Fin 18,(w a:ℤ)*rawAgg 12 (lagTable a)=346684329730682019175970676454596749625318528 := by
  simp_rw [raw12]
  decide +kernel

theorem goal12 : aggregate 12 (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104)=346684329730682019175970676454596749625318528 := by
  have hc : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
    rw [ZMod.card_units_eq_totient]
    decide +kernel
  unfold aggregate
  simp only [WheelSquareSeedOrbit.G,hc]
  decide +kernel

#print axioms agg12
#print axioms goal12
end WheelSquareEvenSeed288Packed
