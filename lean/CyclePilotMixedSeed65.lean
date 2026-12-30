import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=65, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_65 : Fin 8→ℕ := ![0x55b01990851174b8e82ea24c,0x50b6a509daeb60134dae8622,0x315975a00c1602dcb5c4d08ea,0x42422435a71bb2171a709094,0x1882614a198e2683604020a10,0x18a93498e50d576504c89c640,0x322246ba9b484214545b4c108,0x1ae52e3714a8c61c891752ad8]
def tagsS6_65 (a : Fin 8) (j : ZMod 65) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_65 a) j
def weightsS6_65 : Fin 8→ℤ := ![86311519378,12645917549,14467748142,18780569677,2067419819,58714417966,58208442865,3775110853]

theorem reflectS6_65 (a : Fin 8) (j : ZMod 65) :
    tagsS6_65 a (-j)=tagsS6_65 a j := by
  simp [tagsS6_65,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_65_5 : ∀ a (j : ZMod 65),
    ∑ l : Fin 5,tagsS6_65 a (j+(l:ℕ) • (13:ZMod 65))=0 := by
  intro a j
  unfold tagsS6_65
  apply fibre_from_period_raw (N:=65) (Q:=6) 3 (packedS6_65 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_65_13 : ∀ a (j : ZMod 65),
    ∑ l : Fin 13,tagsS6_65 a (j+(l:ℕ) • (5:ZMod 65))=0 := by
  intro a j
  unfold tagsS6_65
  apply fibre_from_period_raw (N:=65) (Q:=6) 3 (packedS6_65 a) 13 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_65 (v : ℕ) (hv : v∈(65:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_65 weightsS6_65 = 2*aggregate v (scaledTarget (N:=65) 1 3 254971146249 2) ∧ fastSum6Total v tagsS6_65 weightsS6_65=0 := by
  have hh : (65:ℕ).divisors={1,5,13,65} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed65 : CoreMarginLaw 65 (TwirlIndex 65 (Fin 8) (Fin 2)) (1/3) 1 := by
  apply unmarkedSixthCore (N:=65) (J:=Fin 8) (by decide) (by decide) 
    tagsS6_65 weightsS6_65 1 3 254971146249 (by decide) (by decide) reflectS6_65
  · intro a p hp hd j
    have he : p∣5^1*13^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_65_5 a j
    · have hp13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_65_13 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_65 v hv).1
  · intro v hv
    exact (rowsS6_65 v hv).2

theorem margin65 : HasMargin 65 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed65 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms seed65
#print axioms margin65
end CyclePilotMixedStartGrid
