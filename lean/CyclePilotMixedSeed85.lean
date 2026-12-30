import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=85, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_85 : Fin 8→ℕ := ![0x472a31d8ca658b6829c710a8229ca54,0x12b6024ea0654a86e1acd4138c14eda5c,0x18652513169363b456ec05862caeb908,0x2b4584517296ea2e25459188cbad0164,0x1524a26d54e821c350168363759019312,0x4354ca2a96b351814aa88a20d229a2c2,0x50629a2b0d4a6d465264b5511340b69c,0x9aa4a44135c09288120276b562429954]
def tagsS6_85 (a : Fin 8) (j : ZMod 85) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_85 a) j
def weightsS6_85 : Fin 8→ℤ := ![120003106701,94846958211,14864440673,29645161728,25253038769,21240936536,85517118132,26830663953]

theorem reflectS6_85 (a : Fin 8) (j : ZMod 85) :
    tagsS6_85 a (-j)=tagsS6_85 a j := by
  simp [tagsS6_85,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_85_5 : ∀ a (j : ZMod 85),
    ∑ l : Fin 5,tagsS6_85 a (j+(l:ℕ) • (17:ZMod 85))=0 := by
  intro a j
  unfold tagsS6_85
  apply fibre_from_period_raw (N:=85) (Q:=6) 3 (packedS6_85 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_85_17 : ∀ a (j : ZMod 85),
    ∑ l : Fin 17,tagsS6_85 a (j+(l:ℕ) • (5:ZMod 85))=0 := by
  intro a j
  unfold tagsS6_85
  apply fibre_from_period_raw (N:=85) (Q:=6) 3 (packedS6_85 a) 17 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_85 (v : ℕ) (hv : v∈(85:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_85 weightsS6_85 = 2*aggregate v (scaledTarget (N:=85) 1 3 418201424703 2) ∧ fastSum6Total v tagsS6_85 weightsS6_85=0 := by
  have hh : (85:ℕ).divisors={1,5,17,85} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed85 : CoreMarginLaw 85 (TwirlIndex 85 (Fin 8) (Fin 2)) (1/3) 1 := by
  apply unmarkedSixthCore (N:=85) (J:=Fin 8) (by decide) (by decide) 
    tagsS6_85 weightsS6_85 1 3 418201424703 (by decide) (by decide) reflectS6_85
  · intro a p hp hd j
    have he : p∣5^1*17^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_85_5 a j
    · have hp17 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_85_17 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_85 v hv).1
  · intro v hv
    exact (rowsS6_85 v hv).2

theorem margin85 : HasMargin 85 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed85 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms seed85
#print axioms margin85
end CyclePilotMixedStartGrid
