import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=143, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_143 : Fin 8→ℕ := ![0x802647438146ac09d6e269415860045460b84a82374436472d622,0xb422db563b4a71829930180d88c30122404a083b038c1a84404912,0xb216419647596186520892a50627104a94ec20c910b2405864a50c,0x16335024bb0aa820a215551b0234512ca9004c08ac14c2a8541298,0x2e88600ac94a29329951454bb140aa011b446a4711b1b36d88888a,0x20b4c0a416054ca51808909020536ca6b6e38eb6a276a658ae84a2,0x258a9356d45529c822aabb1265884aae9305ac220830060555d024,0x51306c06ab5d8128db4e426264208880985170052282c40d4058c4]
def tagsS6_143 (a : Fin 8) (j : ZMod 143) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_143 a) j
def weightsS6_143 : Fin 8→ℤ := ![497195696558,1011914038977,540215343642,278713644900,127988460681,245685837610,500100585297,1065581632347]

theorem reflectS6_143 (a : Fin 8) (j : ZMod 143) :
    tagsS6_143 a (-j)=tagsS6_143 a j := by
  simp [tagsS6_143,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_143_11 : ∀ a (j : ZMod 143),
    ∑ l : Fin 11,tagsS6_143 a (j+(l:ℕ) • (13:ZMod 143))=0 := by
  intro a j
  unfold tagsS6_143
  apply fibre_from_period_raw (N:=143) (Q:=6) 3 (packedS6_143 a) 11 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_143_13 : ∀ a (j : ZMod 143),
    ∑ l : Fin 13,tagsS6_143 a (j+(l:ℕ) • (11:ZMod 143))=0 := by
  intro a j
  unfold tagsS6_143
  apply fibre_from_period_raw (N:=143) (Q:=6) 3 (packedS6_143 a) 13 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reS6_143_1 (a : Fin 8) : lsum 1 (fun r => (rawRe 143 1 3 (packedS6_143 a) r)^2) = (![529,81,121,400,225,1,529,1] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_143_1 (a : Fin 8) : lsum 1 (fun r => (rawIm 143 1 3 (packedS6_143 a) r)^2) = (![169,9,81,324,9,121,9,9] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_143_11 (a : Fin 8) : lsum 11 (fun r => (rawRe 143 11 3 (packedS6_143 a) r)^2) = (![103,89,737,236,323,265,359,277] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_143_11 (a : Fin 8) : lsum 11 (fun r => (rawIm 143 11 3 (packedS6_143 a) r)^2) = (![167,73,209,192,91,41,39,29] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_143_13 (a : Fin 8) : lsum 13 (fun r => (rawRe 143 13 3 (packedS6_143 a) r)^2) = (![251,311,109,394,221,761,411,153] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_143_13 (a : Fin 8) : lsum 13 (fun r => (rawIm 143 13 3 (packedS6_143 a) r)^2) = (![147,63,125,150,77,33,179,41] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_143_143 (a : Fin 8) : lsum 143 (fun r => (rawRe 143 143 3 (packedS6_143 a) r)^2) = (![323,287,263,278,239,323,281,281] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_143_143 (a : Fin 8) : lsum 143 (fun r => (rawIm 143 143 3 (packedS6_143 a) r)^2) = (![83,95,103,98,111,83,97,97] : Fin 8 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsS6_143 (v : ℕ) (hv : v∈(143:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_143 weightsS6_143 = 2*aggregate v (scaledTarget (N:=143) 1 3 4267395240012 2) ∧ fastSum6Total v tagsS6_143 weightsS6_143=0 := by
  unfold tagsS6_143
  apply rows_from_squares v hv 3 packedS6_143 weightsS6_143 3 _ (by decide)
  all_goals
    have hh : (143:ℕ).divisors={1,11,13,143} := by decide +kernel
    rw [hh] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
  all_goals unfold weightedSquares
  all_goals simp only [ite_true,ite_false,Bool.false_eq_true]
  all_goals simp only [reS6_143_1,imS6_143_1,reS6_143_11,imS6_143_11,reS6_143_13,imS6_143_13,reS6_143_143,imS6_143_143]
  all_goals decide +kernel

def seed143 : CoreMarginLaw 143 (TwirlIndex 143 (Fin 8) (Fin 2)) (1/3) 1 := by
  apply unmarkedSixthCore (N:=143) (J:=Fin 8) (by decide) (by decide) 
    tagsS6_143 weightsS6_143 1 3 4267395240012 (by decide) (by decide) reflectS6_143
  · intro a p hp hd j
    have he : p∣11^1*13^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_143_11 a j
    · have hp13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_143_13 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_143 v hv).1
  · intro v hv
    exact (rowsS6_143 v hv).2

theorem margin143 : HasMargin 143 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed143 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms seed143
#print axioms margin143
end CyclePilotMixedStartGrid
