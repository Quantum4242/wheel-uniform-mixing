/- Certificate candidate prepared from private draft. -/
import CyclePilotCorePackedPeriod
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact nonzero scalar average core margin for m=105, q=11, δ=17/50.
Correct distinguished index m/3. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packedQ11_105 : Fin 16→ℕ := ![0x97921693983579a74aa90a25506998478302152684a7331231682,
  0x164a725a99469a50a7503615895a7203023737947a284a0163078,
  0x5278a25a48270733a014681a2865a639484210593771675a72400,
  0x52a976607159a031a19589892873261785984463a388244420539,
  0x5550a7291a1a7133642918009a8a49a3061506826532211427a33,
  0x36600361a12a0928a78753202795a465119a446546533719a4748,
  0x70803a4a77a234621175a815926925822304819075392347a6439,
  0x8812a24470265a13176702a930785965604a344602a80677aa148,
  0x7105a8169261730708aa3922749849720313704556845982a8516,
  0x4809623138375713294a0942180906667a43447a381867226a954,
  0x78130827782466144048563291572a99902231a2478a2052a5a30,
  0x227889707432a9618601461931097a33a8541500382465007193a,
  0x2595a37744a772041a06919a51345a40806365689a046756821a2,
  0x74a3a174115a893765521a6a899701506a2286879401192837201,
  0x382676600214846a75036899837387a42908571598846295aa941,
  0x14924281182a247558960085976039463aa08a3300a4707174086]
def tagsQ11_105 (a : Fin 16) (j : ZMod 105) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_105 a) j
def weightsQ11_105 : Fin 16→ℤ := ![10327900642701979,
  31085705311223851,
  55838567879074319,
  11350392067714493,
  29654369156283521,
  29028646023823917,
  89305862323826219,
  30898974413844101,
  179276717057914674,
  39589730981939936,
  18276638475877381,
  22247162392981158,
  170687361295844355,
  9351713580417371,
  77279865948274389,
  11067662352727036]

theorem reflectQ11_105 (a : Fin 16) (j : ZMod 105) :
    tagsQ11_105 a (-j)=tagsQ11_105 a j := by
  simp [tagsQ11_105,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_105_3 : ∀ a (j : ZMod 105),
    ∑ l : Fin 3,tagsQ11_105 a (j+(l:ℕ) • (35:ZMod 105))=0 := by
  intro a j
  unfold tagsQ11_105
  apply fibre_from_period_raw (N:=105) (Q:=11) 4 (packedQ11_105 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_105_5 : ∀ a (j : ZMod 105),
    ∑ l : Fin 5,tagsQ11_105 a (j+(l:ℕ) • (21:ZMod 105))=0 := by
  intro a j
  unfold tagsQ11_105
  apply fibre_from_period_raw (N:=105) (Q:=11) 4 (packedQ11_105 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_105_7 : ∀ a (j : ZMod 105),
    ∑ l : Fin 7,tagsQ11_105 a (j+(l:ℕ) • (15:ZMod 105))=0 := by
  intro a j
  unfold tagsQ11_105
  apply fibre_from_period_raw (N:=105) (Q:=11) 4 (packedQ11_105 a) 7 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reQ11_105_1 (a : Fin 16) : histScalarBucket 105 11 1 4 (packedQ11_105 a) false = (![910,954,778,602,998,514,602,1130,294,690,1042,646,822,822,954,910] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_1 (a : Fin 16) : histScalarBucket 105 11 1 4 (packedQ11_105 a) true = (![371,-509,-366,239,503,107,19,-157,-201,-157,-190,195,371,151,-201,635] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_3 (a : Fin 16) : histScalarBucket 105 11 3 4 (packedQ11_105 a) false = (![1022,1022,934,1022,934,450,714,1154,934,758,494,846,978,1242,1242,1418] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_3 (a : Fin 16) : histScalarBucket 105 11 3 4 (packedQ11_105 a) true = (![-133,65,186,21,-67,263,241,-463,-661,-265,-166,-177,461,461,285,615] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_5 (a : Fin 16) : histScalarBucket 105 11 5 4 (packedQ11_105 a) false = (![798,1106,1546,1106,1194,974,710,886,1194,930,886,1150,622,1282,1106,754] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_5 (a : Fin 16) : histScalarBucket 105 11 5 4 (packedQ11_105 a) true = (![237,457,292,303,237,-71,39,347,-181,-27,-412,61,39,-27,-379,633] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_7 (a : Fin 16) : histScalarBucket 105 11 7 4 (packedQ11_105 a) false = (![1538,1230,1010,966,1054,878,878,1538,922,922,1406,922,790,1318,1362,1142] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_7 (a : Fin 16) : histScalarBucket 105 11 7 4 (packedQ11_105 a) true = (![-497,229,-266,647,-211,119,-189,-387,339,-343,-156,537,-123,295,-79,471] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_15 (a : Fin 16) : histScalarBucket 105 11 15 4 (packedQ11_105 a) false = (![1146,882,1278,970,882,882,882,1102,1190,1058,750,1146,926,1190,1014,1014] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_15 (a : Fin 16) : histScalarBucket 105 11 15 4 (packedQ11_105 a) true = (![79,233,90,-75,101,57,145,-75,-31,-163,-196,-75,-9,-251,-141,409] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_21 (a : Fin 16) : histScalarBucket 105 11 21 4 (packedQ11_105 a) false = (![1114,1202,938,1158,1202,982,894,1158,938,982,1158,1158,1026,982,1290,1158] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_21 (a : Fin 16) : histScalarBucket 105 11 21 4 (packedQ11_105 a) true = (![-239,3,-74,333,-19,179,-261,-173,-63,-173,14,-107,223,201,47,311] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_35 (a : Fin 16) : histScalarBucket 105 11 35 4 (packedQ11_105 a) false = (![1126,1258,1082,1038,1038,1082,950,1126,1126,1082,1214,994,906,1214,1038,950] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_35 (a : Fin 16) : histScalarBucket 105 11 35 4 (packedQ11_105 a) true = (![-117,81,-18,-117,15,-51,-51,81,15,-51,-18,147,15,-51,-51,213] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_105_105 (a : Fin 16) : histScalarBucket 105 11 105 4 (packedQ11_105 a) false = (![1050,1050,1050,1050,1050,1050,1050,1050,1050,1050,1050,1050,1050,1050,1050,1050] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_105_105 (a : Fin 16) : histScalarBucket 105 11 105 4 (packedQ11_105 a) true = (![-39,27,-6,-39,5,-17,-17,27,5,-17,-6,49,5,-17,-17,71] : Fin 16 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsQ11_105 (v : ℕ) (hv : v∈(105:ℕ).divisors) :
    50*scalarFastTotal v id tagsQ11_105 weightsQ11_105 =
      aggregate v (scaledTarget (N:=105) 17 50 815267269904468700 10) ∧
        scalarFastTotal v Neg.neg tagsQ11_105 weightsQ11_105=0 := by
  unfold tagsQ11_105
  rw [scalarDiffTotal_hist v hv,scalarSumTotal_hist v hv]
  have hh : (105:ℕ).divisors={1,3,5,7,15,21,35,105} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedHistScalar
  all_goals simp only [reQ11_105_1,imQ11_105_1,reQ11_105_3,imQ11_105_3,reQ11_105_5,imQ11_105_5,reQ11_105_7,imQ11_105_7,reQ11_105_15,imQ11_105_15,reQ11_105_21,imQ11_105_21,reQ11_105_35,imQ11_105_35,reQ11_105_105,imQ11_105_105]
  all_goals decide +kernel


def seedQ11_105 : CoreMarginLaw 105 (TwirlIndex 105 (Fin 16) (NonzeroScalar 11)) (17/50) 11 := by
  apply scalarCore (N:=105) (Q:=11) (J:=Fin 16) (by decide) (by decide) (by decide) (by decide)
    tagsQ11_105 weightsQ11_105 17 50 815267269904468700 (by decide) (by decide) reflectQ11_105
  · intro a p hp hd j
    have he : p∣3^1*5^1*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · rcases hp.dvd_mul.mp h₁ with h₁|h₂
      · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
        subst p
        exact fibreQ11_105_3 a j
      · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
        subst p
        exact fibreQ11_105_5 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_105_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_105 v hv).1
  · intro v hv
    exact (rowsQ11_105 v hv).2
  · decide +kernel

theorem physicalSeedQ11_105 : CyclePilotRadical.residueLaw (2*105) :=
  seedQ11_105.physical (by decide) (by decide) (by norm_num)

#print axioms reflectQ11_105
#print axioms fibreQ11_105_3
#print axioms fibreQ11_105_5
#print axioms fibreQ11_105_7
#print axioms rowsQ11_105
#print axioms seedQ11_105
#print axioms physicalSeedQ11_105
end CyclePilotCoreMargin
