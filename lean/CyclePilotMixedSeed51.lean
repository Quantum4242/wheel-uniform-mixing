import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=51, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_51 : Fin 11→ℕ := ![0x25a986e845d302628a5a,0x1362948474ab2db20040,0x1364d75ca29560860318,0x2b9694eb683355861642,0x885a45c1214e1625108,0x2186d6a9002a1dad92da,0x200d18c0851164212918,0x2350d151355a2475b542,0x2584b8d9693a500d3350,0x40834441244c0b02b08,0xa42146305c94ca15914]
def tagsS6_51 (a : Fin 11) (j : ZMod 51) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_51 a) j
def weightsS6_51 : Fin 11→ℤ := ![93693342,85050377,15005121,42099484,65632819,292012094,15406244,235276512,133264520,113445839,192528408]

theorem reflectS6_51 (a : Fin 11) (j : ZMod 51) :
    tagsS6_51 a (-j)=tagsS6_51 a j := by
  simp [tagsS6_51,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_51_3 : ∀ a (j : ZMod 51),
    ∑ l : Fin 3,tagsS6_51 a (j+(l:ℕ) • (17:ZMod 51))=0 := by
  intro a j
  unfold tagsS6_51
  apply fibre_from_period_raw (N:=51) (Q:=6) 3 (packedS6_51 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_51_17 : ∀ a (j : ZMod 51),
    ∑ l : Fin 17,tagsS6_51 a (j+(l:ℕ) • (3:ZMod 51))=0 := by
  intro a j
  unfold tagsS6_51
  apply fibre_from_period_raw (N:=51) (Q:=6) 3 (packedS6_51 a) 17 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_51 (v : ℕ) (hv : v∈(51:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_51 weightsS6_51 = 2*aggregate v (scaledTarget (N:=51) 1 3 1283414760 2) ∧ fastSum6Total v tagsS6_51 weightsS6_51=0 := by
  have hh : (51:ℕ).divisors={1,3,17,51} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed51 : CoreMarginLaw 51 (TwirlIndex 51 (Fin 11) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=51) (J:=Fin 11) (by decide) (by decide) (by decide) 
    tagsS6_51 weightsS6_51 1 3 1283414760 (by decide) (by decide) reflectS6_51
  · intro a p hp hd j
    have he : p∣3^1*17^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_51_3 a j
    · have hp17 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_51_17 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_51 v hv).1
  · intro v hv
    exact (rowsS6_51 v hv).2
  · decide +kernel

theorem margin51 : HasMargin 51 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed51 _ (by decide))

#print axioms seed51
#print axioms margin51
end CyclePilotMixedStartGrid
