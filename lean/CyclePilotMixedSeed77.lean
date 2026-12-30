import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=77, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_77 : Fin 8→ℕ := ![0x16929b4c08906108e2ad1b5d4c1112,0xa881ca422890630ab0216ad6d0a8c,0x10229189a14d5114e5083b628532da,0xd08406eb6e880156d6d5061464908,0x15a68111bb2d35d20c41aa4c2dd454,0x530c84394d550a6961350b54176a,0x458946da4ccb619650c01600914a4,0x15b05a0251004620d21494db900228]
def tagsS6_77 (a : Fin 8) (j : ZMod 77) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_77 a) j
def weightsS6_77 : Fin 8→ℤ := ![30872905931,19556591077,10468584705,19876519596,16202287796,27324687333,82949260376,3471382745]

theorem reflectS6_77 (a : Fin 8) (j : ZMod 77) :
    tagsS6_77 a (-j)=tagsS6_77 a j := by
  simp [tagsS6_77,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_77_7 : ∀ a (j : ZMod 77),
    ∑ l : Fin 7,tagsS6_77 a (j+(l:ℕ) • (11:ZMod 77))=0 := by
  intro a j
  unfold tagsS6_77
  apply fibre_from_period_raw (N:=77) (Q:=6) 3 (packedS6_77 a) 7 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_77_11 : ∀ a (j : ZMod 77),
    ∑ l : Fin 11,tagsS6_77 a (j+(l:ℕ) • (7:ZMod 77))=0 := by
  intro a j
  unfold tagsS6_77
  apply fibre_from_period_raw (N:=77) (Q:=6) 3 (packedS6_77 a) 11 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_77 (v : ℕ) (hv : v∈(77:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_77 weightsS6_77 = 2*aggregate v (scaledTarget (N:=77) 1 3 210722219559 2) ∧ fastSum6Total v tagsS6_77 weightsS6_77=0 := by
  have hh : (77:ℕ).divisors={1,7,11,77} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed77 : CoreMarginLaw 77 (TwirlIndex 77 (Fin 8) (Fin 2)) (1/3) 1 := by
  apply unmarkedSixthCore (N:=77) (J:=Fin 8) (by decide) (by decide) 
    tagsS6_77 weightsS6_77 1 3 210722219559 (by decide) (by decide) reflectS6_77
  · intro a p hp hd j
    have he : p∣7^1*11^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_77_7 a j
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_77_11 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_77 v hv).1
  · intro v hv
    exact (rowsS6_77 v hv).2

theorem margin77 : HasMargin 77 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed77 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms seed77
#print axioms margin77
end CyclePilotMixedStartGrid
