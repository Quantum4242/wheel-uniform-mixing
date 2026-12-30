import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=69, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_69 : Fin 11→ℕ := ![0x5728b202c421a4e28a110089c,0xed9084552204aab0a21b022a0c,0x29436aa2956280d010a258b54,0x14cd4956d056c04a964a128a0,0x2475242089c8d935c55a048564,0x23b08b5054c11c1144298916ca,0x15536931ba98a406ab96a26040a,0x82291b550c2b444a0893102b20,0x14b2e06a388b65211c6ad22824c,0x11a46b6e170861d0a3b54118648,0x6c8837487108cd453548b452d0]
def tagsS6_69 (a : Fin 11) (j : ZMod 69) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_69 a) j
def weightsS6_69 : Fin 11→ℤ := ![10068129,6190480,4859292,2361670,1118176,6323465,60407,10589154,13736667,874262,7353222]

theorem reflectS6_69 (a : Fin 11) (j : ZMod 69) :
    tagsS6_69 a (-j)=tagsS6_69 a j := by
  simp [tagsS6_69,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_69_3 : ∀ a (j : ZMod 69),
    ∑ l : Fin 3,tagsS6_69 a (j+(l:ℕ) • (23:ZMod 69))=0 := by
  intro a j
  unfold tagsS6_69
  apply fibre_from_period_raw (N:=69) (Q:=6) 3 (packedS6_69 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_69_23 : ∀ a (j : ZMod 69),
    ∑ l : Fin 23,tagsS6_69 a (j+(l:ℕ) • (3:ZMod 69))=0 := by
  intro a j
  unfold tagsS6_69
  apply fibre_from_period_raw (N:=69) (Q:=6) 3 (packedS6_69 a) 23 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_69 (v : ℕ) (hv : v∈(69:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_69 weightsS6_69 = 2*aggregate v (scaledTarget (N:=69) 1 3 63534924 2) ∧ fastSum6Total v tagsS6_69 weightsS6_69=0 := by
  have hh : (69:ℕ).divisors={1,3,23,69} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed69 : CoreMarginLaw 69 (TwirlIndex 69 (Fin 11) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=69) (J:=Fin 11) (by decide) (by decide) (by decide) 
    tagsS6_69 weightsS6_69 1 3 63534924 (by decide) (by decide) reflectS6_69
  · intro a p hp hd j
    have he : p∣3^1*23^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_69_3 a j
    · have hp23 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_69_23 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_69 v hv).1
  · intro v hv
    exact (rowsS6_69 v hv).2
  · decide +kernel

theorem margin69 : HasMargin 69 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed69 _ (by decide))

#print axioms seed69
#print axioms margin69
end CyclePilotMixedStartGrid
