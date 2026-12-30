import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=33, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_33 : Fin 11→ℕ := ![0x50d091b842054,0x2850b6ab6b74a,0x255c51d2cb422,0x34540e112c828,0x36e506a5292c0,0x591054d80c6ca,0x2c99610a5444,0x502270c31d440,0x46d0500680712,0x8a82cc8a401c,0x22a5a0310528a]
def tagsS6_33 (a : Fin 11) (j : ZMod 33) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_33 a) j
def weightsS6_33 : Fin 11→ℤ := ![16254519,5836677,13863000,31401180,10752894,34872484,10258703,42154074,9059442,61612989,16858482]

theorem reflectS6_33 (a : Fin 11) (j : ZMod 33) :
    tagsS6_33 a (-j)=tagsS6_33 a j := by
  simp [tagsS6_33,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_33_3 : ∀ a (j : ZMod 33),
    ∑ l : Fin 3,tagsS6_33 a (j+(l:ℕ) • (11:ZMod 33))=0 := by
  intro a j
  unfold tagsS6_33
  apply fibre_from_period_raw (N:=33) (Q:=6) 3 (packedS6_33 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_33_11 : ∀ a (j : ZMod 33),
    ∑ l : Fin 11,tagsS6_33 a (j+(l:ℕ) • (3:ZMod 33))=0 := by
  intro a j
  unfold tagsS6_33
  apply fibre_from_period_raw (N:=33) (Q:=6) 3 (packedS6_33 a) 11 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_33 (v : ℕ) (hv : v∈(33:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_33 weightsS6_33 = 2*aggregate v (scaledTarget (N:=33) 1 3 252924444 2) ∧ fastSum6Total v tagsS6_33 weightsS6_33=0 := by
  have hh : (33:ℕ).divisors={1,3,11,33} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed33 : CoreMarginLaw 33 (TwirlIndex 33 (Fin 11) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=33) (J:=Fin 11) (by decide) (by decide) (by decide) 
    tagsS6_33 weightsS6_33 1 3 252924444 (by decide) (by decide) reflectS6_33
  · intro a p hp hd j
    have he : p∣3^1*11^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_33_3 a j
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_33_11 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_33 v hv).1
  · intro v hv
    exact (rowsS6_33 v hv).2
  · decide +kernel

theorem margin33 : HasMargin 33 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed33 _ (by decide))

#print axioms seed33
#print axioms margin33
end CyclePilotMixedStartGrid
