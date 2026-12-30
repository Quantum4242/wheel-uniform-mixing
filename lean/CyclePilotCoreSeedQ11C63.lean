/- Certificate candidate prepared from private draft. -/
import CyclePilotCorePackedPeriod
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact nonzero scalar average core margin for m=63, q=11, δ=2/5.
Correct distinguished index m/3. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packedQ11_63 : Fin 12→ℕ := ![0x200636a3599010921475456417338524,
  0x8021a61a56592235016730439107a471,
  0x7428827927515037a03a968634212431,
  0x6a328179830a50840219413773672990,
  0x64550a98608927349776411aa28a7326,
  0x7773573034474547470a405412846403,
  0x62414673588a38a59902327719050346,
  0x70796398231852969a57784a37241409,
  0x59a717634258965125340699a8302911,
  0x46661a875888125339a12420394671,
  0x1a08644078236964a673559486312907,
  0x1a73900951524a521294378661963281]
def tagsQ11_63 (a : Fin 12) (j : ZMod 63) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_63 a) j
def weightsQ11_63 : Fin 12→ℤ := ![11974689140,
  20556629740,
  23417142530,
  12863476460,
  13670811630,
  432110745,
  17819126775,
  1458232270,
  7676300270,
  13761796145,
  5400029510,
  12467895845]

theorem reflectQ11_63 (a : Fin 12) (j : ZMod 63) :
    tagsQ11_63 a (-j)=tagsQ11_63 a j := by
  simp [tagsQ11_63,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_63_3 : ∀ a (j : ZMod 63),
    ∑ l : Fin 3,tagsQ11_63 a (j+(l:ℕ) • (21:ZMod 63))=0 := by
  intro a j
  unfold tagsQ11_63
  apply fibre_from_period_raw (N:=63) (Q:=11) 4 (packedQ11_63 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_63_7 : ∀ a (j : ZMod 63),
    ∑ l : Fin 7,tagsQ11_63 a (j+(l:ℕ) • (9:ZMod 63))=0 := by
  intro a j
  unfold tagsQ11_63
  apply fibre_from_period_raw (N:=63) (Q:=11) 4 (packedQ11_63 a) 7 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reQ11_63_1 (a : Fin 12) : histScalarBucket 63 11 1 4 (packedQ11_63 a) false = (![530,398,486,442,266,3610,134,486,442,266,398,398] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_63_1 (a : Fin 12) : histScalarBucket 63 11 1 4 (packedQ11_63 a) true = (![-185,35,-9,90,-97,2939,79,211,79,-141,-141,79] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_63_3 (a : Fin 12) : histScalarBucket 63 11 3 4 (packedQ11_63 a) false = (![382,602,734,822,382,1790,382,426,338,426,690,602] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_63_3 (a : Fin 12) : histScalarBucket 63 11 3 4 (packedQ11_63 a) true = (![-3,85,-465,492,-201,1339,217,-69,41,-25,41,85] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_63_7 (a : Fin 12) : histScalarBucket 63 11 7 4 (packedQ11_63 a) false = (![566,654,522,566,478,830,654,522,962,610,610,522] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_63_7 (a : Fin 12) : histScalarBucket 63 11 7 4 (packedQ11_63 a) true = (![93,5,-61,16,5,445,-149,-39,181,291,-149,-171] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_63_9 (a : Fin 12) : histScalarBucket 63 11 9 4 (packedQ11_63 a) false = (![450,538,714,626,626,1066,538,538,626,670,714,582] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_63_9 (a : Fin 12) : histScalarBucket 63 11 9 4 (packedQ11_63 a) true = (![21,-1,-23,186,-199,395,241,-133,-133,-111,-199,-1] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_63_21 (a : Fin 12) : histScalarBucket 63 11 21 4 (packedQ11_63 a) false = (![570,614,570,658,570,658,702,614,614,702,702,570] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_63_21 (a : Fin 12) : histScalarBucket 63 11 21 4 (packedQ11_63 a) true = (![75,75,-57,42,-57,75,9,-57,-57,9,9,-57] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_63_63 (a : Fin 12) : histScalarBucket 63 11 63 4 (packedQ11_63 a) false = (![630,630,630,630,630,630,630,630,630,630,630,630] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_63_63 (a : Fin 12) : histScalarBucket 63 11 63 4 (packedQ11_63 a) true = (![25,25,-19,14,-19,25,3,-19,-19,3,3,-19] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsQ11_63 (v : ℕ) (hv : v∈(63:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_63 weightsQ11_63 =
      aggregate v (scaledTarget (N:=63) 2 5 141498241060 10) ∧
        scalarFastTotal v Neg.neg tagsQ11_63 weightsQ11_63=0 := by
  unfold tagsQ11_63
  rw [scalarDiffTotal_hist v hv,scalarSumTotal_hist v hv]
  have hh : (63:ℕ).divisors={1,3,7,9,21,63} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedHistScalar
  all_goals simp only [reQ11_63_1,imQ11_63_1,reQ11_63_3,imQ11_63_3,reQ11_63_7,imQ11_63_7,reQ11_63_9,imQ11_63_9,reQ11_63_21,imQ11_63_21,reQ11_63_63,imQ11_63_63]
  all_goals decide +kernel


def seedQ11_63 : CoreMarginLaw 63 (TwirlIndex 63 (Fin 12) (NonzeroScalar 11)) (2/5) 11 := by
  apply scalarCore (N:=63) (Q:=11) (J:=Fin 12) (by decide) (by decide) (by decide) (by decide)
    tagsQ11_63 weightsQ11_63 2 5 141498241060 (by decide) (by decide) reflectQ11_63
  · intro a p hp hd j
    have he : p∣3^2*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ11_63_3 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_63_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_63 v hv).1
  · intro v hv
    exact (rowsQ11_63 v hv).2
  · decide +kernel

theorem physicalSeedQ11_63 : CyclePilotRadical.residueLaw (2*63) :=
  seedQ11_63.physical (by decide) (by decide) (by norm_num)

#print axioms reflectQ11_63
#print axioms fibreQ11_63_3
#print axioms fibreQ11_63_7
#print axioms rowsQ11_63
#print axioms seedQ11_63
#print axioms physicalSeedQ11_63
end CyclePilotCoreMargin
