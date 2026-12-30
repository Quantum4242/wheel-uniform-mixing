import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=91, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_91 : Fin 8→ℕ := ![0x10a2ba2052040d74b265b294124942432d8,0x1a045224b5005045a92444da056ec8d2b1a,0x2c758b2c898a90451003488a18850168020,0x1926172368461d44c8a3a0b858b4ab04b1c,0x15862841a504e500436a92d34100425a11c,0x100296c8a22a944a98acae228d08a55c400,0x1d3608820d2a1a082aca0c542b2e461c24a,0x42436dca2871065d72a953743b0004a2a4]
def tagsS6_91 (a : Fin 8) (j : ZMod 91) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_91 a) j
def weightsS6_91 : Fin 8→ℤ := ![17265383343,364289949245,6580825621,51408310035,41113070419,21841519396,66794657121,63691556344]

theorem reflectS6_91 (a : Fin 8) (j : ZMod 91) :
    tagsS6_91 a (-j)=tagsS6_91 a j := by
  simp [tagsS6_91,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_91_7 : ∀ a (j : ZMod 91),
    ∑ l : Fin 7,tagsS6_91 a (j+(l:ℕ) • (13:ZMod 91))=0 := by
  intro a j
  unfold tagsS6_91
  apply fibre_from_period_raw (N:=91) (Q:=6) 3 (packedS6_91 a) 7 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_91_13 : ∀ a (j : ZMod 91),
    ∑ l : Fin 13,tagsS6_91 a (j+(l:ℕ) • (7:ZMod 91))=0 := by
  intro a j
  unfold tagsS6_91
  apply fibre_from_period_raw (N:=91) (Q:=6) 3 (packedS6_91 a) 13 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_91 (v : ℕ) (hv : v∈(91:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_91 weightsS6_91 = 2*aggregate v (scaledTarget (N:=91) 1 3 632985271524 2) ∧ fastSum6Total v tagsS6_91 weightsS6_91=0 := by
  have hh : (91:ℕ).divisors={1,7,13,91} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed91 : CoreMarginLaw 91 (TwirlIndex 91 (Fin 8) (Fin 2)) (1/3) 1 := by
  apply unmarkedSixthCore (N:=91) (J:=Fin 8) (by decide) (by decide) 
    tagsS6_91 weightsS6_91 1 3 632985271524 (by decide) (by decide) reflectS6_91
  · intro a p hp hd j
    have he : p∣7^1*13^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_91_7 a j
    · have hp13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_91_13 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_91 v hv).1
  · intro v hv
    exact (rowsS6_91 v hv).2

theorem margin91 : HasMargin 91 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed91 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms seed91
#print axioms margin91
end CyclePilotMixedStartGrid
