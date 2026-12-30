import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=39, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_39 : Fin 11→ℕ := ![0xa3a0a4eb34b164,0x5052c061c2e3298,0x2a8ea88b89850a,0x82d34b32926a724,0x4e011d659b55ad8,0xb4b4a4a95a93344,0xc0b15a448a8a9a,0x108802ad06d36e0,0x21a83b6b35b088,0x30ab518c54dd2c2,0x16042aad26e8762]
def tagsS6_39 (a : Fin 11) (j : ZMod 39) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_39 a) j
def weightsS6_39 : Fin 11→ℤ := ![48154242,11921468,1297087,87128671,85131633,47642132,35245689,19813248,53396917,87375445,33683266]

theorem reflectS6_39 (a : Fin 11) (j : ZMod 39) :
    tagsS6_39 a (-j)=tagsS6_39 a j := by
  simp [tagsS6_39,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_39_3 : ∀ a (j : ZMod 39),
    ∑ l : Fin 3,tagsS6_39 a (j+(l:ℕ) • (13:ZMod 39))=0 := by
  intro a j
  unfold tagsS6_39
  apply fibre_from_period_raw (N:=39) (Q:=6) 3 (packedS6_39 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_39_13 : ∀ a (j : ZMod 39),
    ∑ l : Fin 13,tagsS6_39 a (j+(l:ℕ) • (3:ZMod 39))=0 := by
  intro a j
  unfold tagsS6_39
  apply fibre_from_period_raw (N:=39) (Q:=6) 3 (packedS6_39 a) 13 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_39 (v : ℕ) (hv : v∈(39:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_39 weightsS6_39 = 2*aggregate v (scaledTarget (N:=39) 1 3 510789798 2) ∧ fastSum6Total v tagsS6_39 weightsS6_39=0 := by
  have hh : (39:ℕ).divisors={1,3,13,39} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed39 : CoreMarginLaw 39 (TwirlIndex 39 (Fin 11) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=39) (J:=Fin 11) (by decide) (by decide) (by decide) 
    tagsS6_39 weightsS6_39 1 3 510789798 (by decide) (by decide) reflectS6_39
  · intro a p hp hd j
    have he : p∣3^1*13^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_39_3 a j
    · have hp13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_39_13 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_39 v hv).1
  · intro v hv
    exact (rowsS6_39 v hv).2
  · decide +kernel

theorem margin39 : HasMargin 39 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed39 _ (by decide))

#print axioms seed39
#print axioms margin39
end CyclePilotMixedStartGrid
