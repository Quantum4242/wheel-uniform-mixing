import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=55, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_55 : Fin 8→ℕ := ![0x8838c011571055091d55a,0x4a2c354d16d2a96a36e4,0xb1262c7634cba515156c2,0x6d4441b0a15262874a014,0x40b50d30ca892ab660b02,0x84a040a2434330031332a,0x96b4108e3a8a28c00d664,0x42322b74aa957290aa558]
def tagsS6_55 (a : Fin 8) (j : ZMod 55) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_55 a) j
def weightsS6_55 : Fin 8→ℤ := ![4480717029,3211402707,385804927,1027421397,1100573510,143083128,1837668264,4227532251]

theorem reflectS6_55 (a : Fin 8) (j : ZMod 55) :
    tagsS6_55 a (-j)=tagsS6_55 a j := by
  simp [tagsS6_55,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_55_5 : ∀ a (j : ZMod 55),
    ∑ l : Fin 5,tagsS6_55 a (j+(l:ℕ) • (11:ZMod 55))=0 := by
  intro a j
  unfold tagsS6_55
  apply fibre_from_period_raw (N:=55) (Q:=6) 3 (packedS6_55 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_55_11 : ∀ a (j : ZMod 55),
    ∑ l : Fin 11,tagsS6_55 a (j+(l:ℕ) • (5:ZMod 55))=0 := by
  intro a j
  unfold tagsS6_55
  apply fibre_from_period_raw (N:=55) (Q:=6) 3 (packedS6_55 a) 11 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_55 (v : ℕ) (hv : v∈(55:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_55 weightsS6_55 = 2*aggregate v (scaledTarget (N:=55) 1 3 16414203213 2) ∧ fastSum6Total v tagsS6_55 weightsS6_55=0 := by
  have hh : (55:ℕ).divisors={1,5,11,55} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed55 : CoreMarginLaw 55 (TwirlIndex 55 (Fin 8) (Fin 2)) (1/3) 1 := by
  apply unmarkedSixthCore (N:=55) (J:=Fin 8) (by decide) (by decide) 
    tagsS6_55 weightsS6_55 1 3 16414203213 (by decide) (by decide) reflectS6_55
  · intro a p hp hd j
    have he : p∣5^1*11^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_55_5 a j
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_55_11 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_55 v hv).1
  · intro v hv
    exact (rowsS6_55 v hv).2

theorem margin55 : HasMargin 55 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed55 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms seed55
#print axioms margin55
end CyclePilotMixedStartGrid
