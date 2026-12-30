import CyclePilotCoreScalarCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact nonzero scalar average core margin for m=21, q=13, δ=2/5.
Correct distinguished index m/3. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packedQ13_21 : Fin 8→ℕ := ![0x4b308927620,
  0x17641c39765,
  0xa16b2c88054,
  0xca3500683a3,
  0xac3b9403a14,
  0x4ac36b90587,
  0x5ca19426a7b,
  0x53a449ba1c5]
def tagsQ13_21 (a : Fin 8) (j : ZMod 21) : ZMod 13 :=
  CyclePilotPackedOdd.label 4 (packedQ13_21 a) j
def weightsQ13_21 : Fin 8→ℤ := ![2200,
  130,
  1060,
  317,
  1621,
  16485,
  6292,
  495]

theorem reflectQ13_21 (a : Fin 8) (j : ZMod 21) :
    tagsQ13_21 a (-j)=tagsQ13_21 a j := by
  simp [tagsQ13_21,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ13_21_3 : ∀ a (j : ZMod 21),
    ∑ l : Fin 3,tagsQ13_21 a (j+(l:ℕ) • (7:ZMod 21))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibreQ13_21_7 : ∀ a (j : ZMod 21),
    ∑ l : Fin 7,tagsQ13_21 a (j+(l:ℕ) • (3:ZMod 21))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rowsQ13_21 (v : ℕ) (hv : v∈(21:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ13_21 weightsQ13_21 =
      aggregate v (scaledTarget (N:=21) 2 5 28600 12) ∧
        scalarFastTotal v Neg.neg tagsQ13_21 weightsQ13_21=0 := by
  have hh : (21:ℕ).divisors={1,3,7,21} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seedQ13_21 : CoreMarginLaw 21 (TwirlIndex 21 (Fin 8) (NonzeroScalar 13)) (2/5) 13 := by
  apply scalarCore (N:=21) (Q:=13) (J:=Fin 8) (by decide) (by decide) (by decide) (by decide)
    tagsQ13_21 weightsQ13_21 2 5 28600 (by decide) (by decide) reflectQ13_21
  · intro a p hp hd j
    have he : p∣3^1*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ13_21_3 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ13_21_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ13_21 v hv).1
  · intro v hv
    exact (rowsQ13_21 v hv).2
  · decide +kernel

theorem physicalSeedQ13_21 : CyclePilotRadical.residueLaw (2*21) :=
  seedQ13_21.physical (by decide) (by decide) (by norm_num)

#print axioms reflectQ13_21
#print axioms fibreQ13_21_3
#print axioms fibreQ13_21_7
#print axioms rowsQ13_21
#print axioms seedQ13_21
#print axioms physicalSeedQ13_21
end CyclePilotCoreMargin
