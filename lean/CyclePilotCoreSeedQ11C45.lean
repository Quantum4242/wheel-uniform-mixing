/- Certificate candidate prepared from private draft. -/
import CyclePilotCorePackedPeriod
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact nonzero scalar average core margin for m=45, q=11, δ=2/5.
Correct distinguished index m/3. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packedQ11_45 : Fin 12→ℕ := ![0x704011a0940a6a13111a630,
  0x266a2861a3237a276997069,
  0x4851289537a62316044a7a1,
  0x42aa5908214453076782196,
  0x239a68725640570918118a7,
  0x21a1a920a3a961729612aa0,
  0xa051106a074389842976452,
  0x9510584645a89120513793a,
  0xa6460527106937019475688,
  0x7a102930628779403341020,
  0x3957a399693a7a9a3a59a74,
  0x29932410684789364515a40]
def tagsQ11_45 (a : Fin 12) (j : ZMod 45) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_45 a) j
def weightsQ11_45 : Fin 12→ℤ := ![18694205,
  9555841410,
  75632109285,
  468440109565,
  329604037455,
  37618887510,
  6219335615,
  24109194620,
  160779568810,
  9764843065,
  1775021840,
  60209097080]

theorem reflectQ11_45 (a : Fin 12) (j : ZMod 45) :
    tagsQ11_45 a (-j)=tagsQ11_45 a j := by
  simp [tagsQ11_45,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_45_3 : ∀ a (j : ZMod 45),
    ∑ l : Fin 3,tagsQ11_45 a (j+(l:ℕ) • (15:ZMod 45))=0 := by
  intro a j
  unfold tagsQ11_45
  apply fibre_from_period_raw (N:=45) (Q:=11) 4 (packedQ11_45 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_45_5 : ∀ a (j : ZMod 45),
    ∑ l : Fin 5,tagsQ11_45 a (j+(l:ℕ) • (9:ZMod 45))=0 := by
  intro a j
  unfold tagsQ11_45
  apply fibre_from_period_raw (N:=45) (Q:=11) 4 (packedQ11_45 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reQ11_45_1 (a : Fin 12) : histScalarBucket 45 11 1 4 (packedQ11_45 a) false = (![1770,1154,186,142,186,1726,142,406,406,714,2474,318] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_45_1 (a : Fin 12) : histScalarBucket 45 11 1 4 (packedQ11_45 a) true = (![1154,-661,87,-1,-133,1242,43,-309,87,362,-1717,-166] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_45_3 (a : Fin 12) : histScalarBucket 45 11 3 4 (packedQ11_45 a) false = (![986,502,326,370,414,722,238,634,326,414,1030,414] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_45_3 (a : Fin 12) : histScalarBucket 45 11 3 4 (packedQ11_45 a) true = (![678,-213,73,73,-191,480,73,117,-15,238,-587,84] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_45_5 (a : Fin 12) : histScalarBucket 45 11 5 4 (packedQ11_45 a) false = (![574,926,398,310,398,926,354,486,618,354,706,442] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_45_5 (a : Fin 12) : histScalarBucket 45 11 5 4 (packedQ11_45 a) true = (![244,-339,-75,-53,-53,266,13,-97,321,24,-317,-130] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_45_9 (a : Fin 12) : histScalarBucket 45 11 9 4 (packedQ11_45 a) false = (![578,446,578,402,490,402,446,358,358,358,842,446] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_45_9 (a : Fin 12) : histScalarBucket 45 11 9 4 (packedQ11_45 a) true = (![182,-71,105,-5,-137,160,-71,39,171,226,-181,72] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_45_15 (a : Fin 12) : histScalarBucket 45 11 15 4 (packedQ11_45 a) false = (![426,558,470,426,426,690,382,514,426,426,382,470] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_45_15 (a : Fin 12) : histScalarBucket 45 11 15 4 (packedQ11_45 a) true = (![162,-69,-69,-3,-3,-36,63,-3,63,162,-135,-36] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_45_45 (a : Fin 12) : histScalarBucket 45 11 45 4 (packedQ11_45 a) false = (![450,450,450,450,450,450,450,450,450,450,450,450] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_45_45 (a : Fin 12) : histScalarBucket 45 11 45 4 (packedQ11_45 a) true = (![54,-23,-23,-1,-1,-12,21,-1,21,54,-45,-12] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsQ11_45 (v : ℕ) (hv : v∈(45:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_45 weightsQ11_45 =
      aggregate v (scaledTarget (N:=45) 2 5 1183726740460 10) ∧
        scalarFastTotal v Neg.neg tagsQ11_45 weightsQ11_45=0 := by
  unfold tagsQ11_45
  rw [scalarDiffTotal_hist v hv,scalarSumTotal_hist v hv]
  have hh : (45:ℕ).divisors={1,3,5,9,15,45} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedHistScalar
  all_goals simp only [reQ11_45_1,imQ11_45_1,reQ11_45_3,imQ11_45_3,reQ11_45_5,imQ11_45_5,reQ11_45_9,imQ11_45_9,reQ11_45_15,imQ11_45_15,reQ11_45_45,imQ11_45_45]
  all_goals decide +kernel


def seedQ11_45 : CoreMarginLaw 45 (TwirlIndex 45 (Fin 12) (NonzeroScalar 11)) (2/5) 11 := by
  apply scalarCore (N:=45) (Q:=11) (J:=Fin 12) (by decide) (by decide) (by decide) (by decide)
    tagsQ11_45 weightsQ11_45 2 5 1183726740460 (by decide) (by decide) reflectQ11_45
  · intro a p hp hd j
    have he : p∣3^2*5^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ11_45_3 a j
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_45_5 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_45 v hv).1
  · intro v hv
    exact (rowsQ11_45 v hv).2
  · decide +kernel

theorem physicalSeedQ11_45 : CyclePilotRadical.residueLaw (2*45) :=
  seedQ11_45.physical (by decide) (by decide) (by norm_num)

#print axioms reflectQ11_45
#print axioms fibreQ11_45_3
#print axioms fibreQ11_45_5
#print axioms rowsQ11_45
#print axioms seedQ11_45
#print axioms physicalSeedQ11_45
end CyclePilotCoreMargin
