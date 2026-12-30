import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=15, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_15 : Fin 11→ℕ := ![0x102500,
  0x65428a,
  0xaa971a,
  0x2c9854,
  0x49d2e8,
  0x6020e0,
  0x5044a0,
  0x8950aa,
  0x92924a,
  0x66062c,
  0x6a89a]
def tags6_15 (a : Fin 11) (j : ZMod 15) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_15 a) j
def weights6_15 : Fin 11→ℤ := ![6447208,
  654171,
  8062606,
  69491,
  11710260,
  2329977,
  2933075,
  1685466,
  13418091,
  21080883,
  1870332]

theorem reflect6_15 (a : Fin 11) (j : ZMod 15) :
    tags6_15 a (-j)=tags6_15 a j := by
  simp [tags6_15,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_15_3 : ∀ a (j : ZMod 15),
    ∑ l : Fin 3,tags6_15 a (j+(l:ℕ) • (5:ZMod 15))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_15_5 : ∀ a (j : ZMod 15),
    ∑ l : Fin 5,tags6_15 a (j+(l:ℕ) • (3:ZMod 15))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_15 (v : ℕ) (hv : v∈(15:ℕ).divisors) :
    5*fastDiff6Total v tags6_15 weights6_15 =
      2*aggregate v (scaledTarget (N:=15) 2 5 70261560 2) ∧
        fastSum6Total v tags6_15 weights6_15=0 := by
  have hh : (15:ℕ).divisors={1,3,5,15} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_15 : CoreMarginLaw 15 (TwirlIndex 15 (Fin 11) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=15) (J:=Fin 11) (by decide) (by decide) (by decide)
    tags6_15 weights6_15 2 5 70261560 (by decide) (by decide) reflect6_15
  · intro a p hp hd j
    have he : p∣3^1*5^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibre6_15_3 a j
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_15_5 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_15 v hv).1
  · intro v hv
    exact (rows6_15 v hv).2
  · decide +kernel

theorem physicalSeed6_15 : CyclePilotRadical.residueLaw (2*15) :=
  seed6_15.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_15
#print axioms fibre6_15_3
#print axioms fibre6_15_5
#print axioms rows6_15
#print axioms seed6_15
#print axioms physicalSeed6_15
end CyclePilotCoreMargin
