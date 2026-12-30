import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=75, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_75 : Fin 15→ℕ := ![0xb964b2db24863b020852aa8ab0e4,
  0xda5929335594460508ca43a84852,
  0x2c3aa0908085a65a9b8224aa894,
  0x2930156a29c4c57628d54420512c0,
  0x1845b75291c559569891824841a20,
  0x2965a08190580da9189c76146db18,
  0x2121505c851313aed21db0d851862,
  0x2d6a16d04c35201496152190d8480,
  0x2001404d76134965d6240c92e4484,
  0x26d04e47256542eb21b8856e821c,
  0x2ba5428b42555434949536370388c,
  0x1b64102b4db5690c46c300842a880,
  0xd2e9a1bb12a8555b45a0c414b282,
  0x2a4226e52ed4254a845c6834642e2,
  0xb6840082c43194100136e452a528]
def tags6_75 (a : Fin 15) (j : ZMod 75) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_75 a) j
def weights6_75 : Fin 15→ℤ := ![894087298357087435,
  4235021427595465348,
  26522930538642113960,
  2364333130782482262,
  959858452346652664,
  14505530847558935946,
  7940248950849633282,
  354317896724427114,
  2986121053049163262,
  1951490433277960868,
  4970734846010992524,
  12537172988074957144,
  8745025133267881421,
  5199798603766070180,
  1001515826920729010]

theorem reflect6_75 (a : Fin 15) (j : ZMod 75) :
    tags6_75 a (-j)=tags6_75 a j := by
  simp [tags6_75,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_75_3 : ∀ a (j : ZMod 75),
    ∑ l : Fin 3,tags6_75 a (j+(l:ℕ) • (25:ZMod 75))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_75_5 : ∀ a (j : ZMod 75),
    ∑ l : Fin 5,tags6_75 a (j+(l:ℕ) • (15:ZMod 75))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_75 (v : ℕ) (hv : v∈(75:ℕ).divisors) :
    5*fastDiff6Total v tags6_75 weights6_75 =
      2*aggregate v (scaledTarget (N:=75) 2 5 95168187427224552420 2) ∧
        fastSum6Total v tags6_75 weights6_75=0 := by
  have hh : (75:ℕ).divisors={1,3,5,15,25,75} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_75 : CoreMarginLaw 75 (TwirlIndex 75 (Fin 15) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=75) (J:=Fin 15) (by decide) (by decide) (by decide)
    tags6_75 weights6_75 2 5 95168187427224552420 (by decide) (by decide) reflect6_75
  · intro a p hp hd j
    have he : p∣3^1*5^2 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibre6_75_3 a j
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_75_5 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_75 v hv).1
  · intro v hv
    exact (rows6_75 v hv).2
  · decide +kernel

theorem physicalSeed6_75 : CyclePilotRadical.residueLaw (2*75) :=
  seed6_75.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_75
#print axioms fibre6_75_3
#print axioms fibre6_75_5
#print axioms rows6_75
#print axioms seed6_75
#print axioms physicalSeed6_75
end CyclePilotCoreMargin
