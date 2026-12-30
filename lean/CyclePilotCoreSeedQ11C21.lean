import CyclePilotCoreScalarCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact nonzero scalar average core margin for m=21, q=11, δ=2/5.
Correct distinguished index m/3. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packedQ11_21 : Fin 8→ℕ := ![0x335a6271602,
  0xa1672a84038,
  0x8313124a695,
  0x967021a3420,
  0x7836510423a,
  0x28a54954581,
  0xa64389107a5,
  0x8176624a89a]
def tagsQ11_21 (a : Fin 8) (j : ZMod 21) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_21 a) j
def weightsQ11_21 : Fin 8→ℤ := ![165,
  3480,
  740,
  815,
  75,
  5,
  3615,
  70]

theorem reflectQ11_21 (a : Fin 8) (j : ZMod 21) :
    tagsQ11_21 a (-j)=tagsQ11_21 a j := by
  simp [tagsQ11_21,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_21_3 : ∀ a (j : ZMod 21),
    ∑ l : Fin 3,tagsQ11_21 a (j+(l:ℕ) • (7:ZMod 21))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibreQ11_21_7 : ∀ a (j : ZMod 21),
    ∑ l : Fin 7,tagsQ11_21 a (j+(l:ℕ) • (3:ZMod 21))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rowsQ11_21 (v : ℕ) (hv : v∈(21:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_21 weightsQ11_21 =
      aggregate v (scaledTarget (N:=21) 2 5 8965 10) ∧
        scalarFastTotal v Neg.neg tagsQ11_21 weightsQ11_21=0 := by
  have hh : (21:ℕ).divisors={1,3,7,21} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seedQ11_21 : CoreMarginLaw 21 (TwirlIndex 21 (Fin 8) (NonzeroScalar 11)) (2/5) 11 := by
  apply scalarCore (N:=21) (Q:=11) (J:=Fin 8) (by decide) (by decide) (by decide) (by decide)
    tagsQ11_21 weightsQ11_21 2 5 8965 (by decide) (by decide) reflectQ11_21
  · intro a p hp hd j
    have he : p∣3^1*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ11_21_3 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_21_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_21 v hv).1
  · intro v hv
    exact (rowsQ11_21 v hv).2
  · decide +kernel

theorem physicalSeedQ11_21 : CyclePilotRadical.residueLaw (2*21) :=
  seedQ11_21.physical (by decide) (by decide) (by norm_num)

#print axioms reflectQ11_21
#print axioms fibreQ11_21_3
#print axioms fibreQ11_21_7
#print axioms rowsQ11_21
#print axioms seedQ11_21
#print axioms physicalSeedQ11_21
end CyclePilotCoreMargin
