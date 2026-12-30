import WheelSquareEvenSeed288PackedAgg1
import WheelSquareEvenSeed288PackedAgg2
import WheelSquareEvenSeed288PackedAgg3
import WheelSquareEvenSeed288PackedAgg4
import WheelSquareEvenSeed288PackedAgg6
import WheelSquareEvenSeed288PackedAgg8
import WheelSquareEvenSeed288PackedAgg9
import WheelSquareEvenSeed288PackedAgg12
import WheelSquareEvenSeed288PackedAgg16
import WheelSquareEvenSeed288PackedAgg18
import WheelSquareEvenSeed288PackedAgg24
import WheelSquareEvenSeed288PackedAgg32
import WheelSquareEvenSeed288PackedAgg36
import WheelSquareEvenSeed288PackedAgg48
import WheelSquareEvenSeed288PackedAgg72
import WheelSquareEvenSeed288PackedAgg96
import WheelSquareEvenSeed288PackedAgg144
import WheelSquareEvenSeed288PackedAgg288
import WheelSquareEvenSeed288PackedRow0Raw
import WheelSquareEvenSeed288PackedRow1Raw
import WheelSquareEvenSeed288PackedRow2Raw
import WheelSquareEvenSeed288PackedRow3Raw
import WheelSquareEvenSeed288PackedRow4Raw
import WheelSquareEvenSeed288PackedRow5Raw
import WheelSquareEvenSeed288PackedRow6Raw
import WheelSquareEvenSeed288PackedRow7Raw
import WheelSquareEvenSeed288PackedRow8Raw
import WheelSquareEvenSeed288PackedRow9Raw
import WheelSquareEvenSeed288PackedRow10Raw
import WheelSquareEvenSeed288PackedRow11Raw
import WheelSquareEvenSeed288PackedRow12Raw
import WheelSquareEvenSeed288PackedRow13Raw
import WheelSquareEvenSeed288PackedRow14Raw
import WheelSquareEvenSeed288PackedRow15Raw
import WheelSquareEvenSeed288PackedRow16Raw
import WheelSquareEvenSeed288PackedRow17Raw

noncomputable section
namespace WheelSquareEvenSeed288Packed
open scoped BigOperators
open Finset WheelSeedReadout WheelSquareEvenSeedLaw WheelOddFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem tab (a:Fin 18) (d:ZMod 288) : lagInt (s:=17) (f a) d=lagTable a d := by
  fin_cases a
  · exact tab0 d
  · exact tab1 d
  · exact tab2 d
  · exact tab3 d
  · exact tab4 d
  · exact tab5 d
  · exact tab6 d
  · exact tab7 d
  · exact tab8 d
  · exact tab9 d
  · exact tab10 d
  · exact tab11 d
  · exact tab12 d
  · exact tab13 d
  · exact tab14 d
  · exact tab15 d
  · exact tab16 d
  · exact tab17 d
private theorem hcard : Fintype.card (CyclePilotSixthCertificate.UnitIndex 288)=96 := by
  rw [ZMod.card_units_eq_totient]
  decide +kernel

private theorem cert (v:ℕ) (hv:v∈(288:ℕ).divisors) :
    (Fintype.card (CyclePilotSixthCertificate.UnitIndex 288):ℤ)*
      CyclePilotCoreMargin.aggregate v (fun d:ZMod 288=>∑ a:Fin 18,(w a:ℤ)*lagInt (s:=17) (f a) d)=
        CyclePilotCoreMargin.aggregate v (WheelSquareSeedOrbit.G (m:=144) (s:=17) 740055820983958013597770289385358207104) := by
  simp_rw [tab]
  rw [WheelRawOrbitTable.weightedAgg,hcard]
  norm_num only [Nat.cast_ofNat]
  rw [show (288:ℕ).divisors={1,2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [agg1,goal1]
  · rw [agg2,goal2]
  · rw [agg3,goal3]
  · rw [agg4,goal4]
  · rw [agg6,goal6]
  · rw [agg8,goal8]
  · rw [agg9,goal9]
  · rw [agg12,goal12]
  · rw [agg16,goal16]
  · rw [agg18,goal18]
  · rw [agg24,goal24]
  · rw [agg32,goal32]
  · rw [agg36,goal36]
  · rw [agg48,goal48]
  · rw [agg72,goal72]
  · rw [agg96,goal96]
  · rw [agg144,goal144]
  · rw [agg288,goal288]
theorem late (B:ℝ) (hB:0≤B) : lateLaw 288 B := by
  have hs : WheelPhaseLaw.q 288=(17:ℝ) :=
    WheelSquareBudget.square_q (by decide +kernel : 288+1=17^2)
  exact WheelSquareSeedOrbit.seed_from_aggregates (m:=144) (s:=17) (by decide +kernel) hs B hB f g0 fibres w 740055820983958013597770289385358207104
    (by decide +kernel) mass cert
#print axioms late
end WheelSquareEvenSeed288Packed
