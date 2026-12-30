import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=21, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_21 : Fin 11→ℕ := ![0x40a00a02,
  0x90104110,
  0x922d248c,
  0x1244e132a,
  0x22aa9ad2,
  0xcd15b090,
  0x10dac9322,
  0xa460da50,
  0x10b01b12,
  0x1c6cb6a8,
  0x6380509c]
def tags6_21 (a : Fin 11) (j : ZMod 21) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_21 a) j
def weights6_21 : Fin 11→ℤ := ![8057435,
  438801034,
  60032059,
  154678134,
  826483372,
  204373216,
  327815195,
  468689510,
  63960439,
  174484740,
  1131670366]

theorem reflect6_21 (a : Fin 11) (j : ZMod 21) :
    tags6_21 a (-j)=tags6_21 a j := by
  simp [tags6_21,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_21_3 : ∀ a (j : ZMod 21),
    ∑ l : Fin 3,tags6_21 a (j+(l:ℕ) • (7:ZMod 21))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_21_7 : ∀ a (j : ZMod 21),
    ∑ l : Fin 7,tags6_21 a (j+(l:ℕ) • (3:ZMod 21))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_21 (v : ℕ) (hv : v∈(21:ℕ).divisors) :
    5*fastDiff6Total v tags6_21 weights6_21 =
      2*aggregate v (scaledTarget (N:=21) 2 5 3859045500 2) ∧
        fastSum6Total v tags6_21 weights6_21=0 := by
  have hh : (21:ℕ).divisors={1,3,7,21} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_21 : CoreMarginLaw 21 (TwirlIndex 21 (Fin 11) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=21) (J:=Fin 11) (by decide) (by decide) (by decide)
    tags6_21 weights6_21 2 5 3859045500 (by decide) (by decide) reflect6_21
  · intro a p hp hd j
    have he : p∣3^1*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibre6_21_3 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_21_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_21 v hv).1
  · intro v hv
    exact (rows6_21 v hv).2
  · decide +kernel

theorem physicalSeed6_21 : CyclePilotRadical.residueLaw (2*21) :=
  seed6_21.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_21
#print axioms fibre6_21_3
#print axioms fibre6_21_7
#print axioms rows6_21
#print axioms seed6_21
#print axioms physicalSeed6_21
end CyclePilotCoreMargin
