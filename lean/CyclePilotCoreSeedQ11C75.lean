/- Certificate candidate prepared from private draft. -/
import CyclePilotCorePackedPeriod
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact nonzero scalar average core margin for m=75, q=11, δ=2/5.
Correct distinguished index m/3. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packedQ11_75 : Fin 12→ℕ := ![0xa183257675206399a78287044863114795808a,
  0x632048638335a79145187772506240643a7aa2,
  0x2633967325579593124469658102a7106838a4,
  0x56688a81454a8347592637751509706112a396,
  0xa84192a68964845551727a2248150675498036,
  0x18a216384299869285150503a0014a079a7476,
  0xa75253570a3151864116a494a2085725376091,
  0x1279967489a0215a910aa43567553246891a0,
  0xa2771197316585384628041575430a20942216,
  0x3515057718064606a532268971820941a080a3,
  0x657080573324780a76526a05411418919199a8,
  0x790646026811926729a0a8705a248851037484]
def tagsQ11_75 (a : Fin 12) (j : ZMod 75) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_75 a) j
def weightsQ11_75 : Fin 12→ℤ := ![5258356952,
  1518522213,
  598133171,
  4264634268,
  1516527504,
  5020674600,
  1736611691,
  2701726805,
  764906892,
  362495201,
  5895443756,
  80961802]

theorem reflectQ11_75 (a : Fin 12) (j : ZMod 75) :
    tagsQ11_75 a (-j)=tagsQ11_75 a j := by
  simp [tagsQ11_75,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_75_3 : ∀ a (j : ZMod 75),
    ∑ l : Fin 3,tagsQ11_75 a (j+(l:ℕ) • (25:ZMod 75))=0 := by
  intro a j
  unfold tagsQ11_75
  apply fibre_from_period_raw (N:=75) (Q:=11) 4 (packedQ11_75 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_75_5 : ∀ a (j : ZMod 75),
    ∑ l : Fin 5,tagsQ11_75 a (j+(l:ℕ) • (15:ZMod 75))=0 := by
  intro a j
  unfold tagsQ11_75
  apply fibre_from_period_raw (N:=75) (Q:=11) 4 (packedQ11_75 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reQ11_75_1 (a : Fin 12) : histScalarBucket 75 11 1 4 (packedQ11_75 a) false = (![502,634,502,414,722,326,590,458,502,590,370,634] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_75_1 (a : Fin 12) : histScalarBucket 75 11 1 4 (packedQ11_75 a) true = (![-81,-81,227,227,-301,95,51,194,-389,359,-169,-301] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_75_3 (a : Fin 12) : histScalarBucket 75 11 3 4 (packedQ11_75 a) false = (![754,1282,578,402,754,622,578,446,446,402,754,710] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_75_3 (a : Fin 12) : histScalarBucket 75 11 3 4 (packedQ11_75 a) true = (![-115,765,83,237,127,-5,215,160,-49,171,-445,105] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_75_5 (a : Fin 12) : histScalarBucket 75 11 5 4 (packedQ11_75 a) false = (![734,602,558,558,470,426,954,690,822,514,998,822] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_75_5 (a : Fin 12) : histScalarBucket 75 11 5 4 (packedQ11_75 a) true = (![-157,-135,-25,-157,-113,195,-399,338,-267,283,129,349] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_75_15 (a : Fin 12) : histScalarBucket 75 11 15 4 (packedQ11_75 a) false = (![934,714,626,626,802,582,846,714,670,538,758,758] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_75_15 (a : Fin 12) : histScalarBucket 75 11 15 4 (packedQ11_75 a) true = (![109,43,109,-67,-23,65,-133,10,-45,109,-89,175] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_75_25 (a : Fin 12) : histScalarBucket 75 11 25 4 (packedQ11_75 a) false = (![666,754,666,842,710,710,798,754,710,842,754,710] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_75_25 (a : Fin 12) : histScalarBucket 75 11 25 4 (packedQ11_75 a) true = (![-27,-27,-93,-93,-93,105,-27,6,-27,171,39,105] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_75_75 (a : Fin 12) : histScalarBucket 75 11 75 4 (packedQ11_75 a) false = (![750,750,750,750,750,750,750,750,750,750,750,750] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem imQ11_75_75 (a : Fin 12) : histScalarBucket 75 11 75 4 (packedQ11_75 a) true = (![-9,-9,-31,-31,-31,35,-9,2,-9,57,13,35] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsQ11_75 (v : ℕ) (hv : v∈(75:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_75 weightsQ11_75 =
      aggregate v (scaledTarget (N:=75) 2 5 29718994855 10) ∧
        scalarFastTotal v Neg.neg tagsQ11_75 weightsQ11_75=0 := by
  unfold tagsQ11_75
  rw [scalarDiffTotal_hist v hv,scalarSumTotal_hist v hv]
  have hh : (75:ℕ).divisors={1,3,5,15,25,75} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedHistScalar
  all_goals simp only [reQ11_75_1,imQ11_75_1,reQ11_75_3,imQ11_75_3,reQ11_75_5,imQ11_75_5,reQ11_75_15,imQ11_75_15,reQ11_75_25,imQ11_75_25,reQ11_75_75,imQ11_75_75]
  all_goals decide +kernel


def seedQ11_75 : CoreMarginLaw 75 (TwirlIndex 75 (Fin 12) (NonzeroScalar 11)) (2/5) 11 := by
  apply scalarCore (N:=75) (Q:=11) (J:=Fin 12) (by decide) (by decide) (by decide) (by decide)
    tagsQ11_75 weightsQ11_75 2 5 29718994855 (by decide) (by decide) reflectQ11_75
  · intro a p hp hd j
    have he : p∣3^1*5^2 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ11_75_3 a j
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_75_5 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_75 v hv).1
  · intro v hv
    exact (rowsQ11_75 v hv).2
  · decide +kernel

theorem physicalSeedQ11_75 : CyclePilotRadical.residueLaw (2*75) :=
  seedQ11_75.physical (by decide) (by decide) (by norm_num)

#print axioms reflectQ11_75
#print axioms fibreQ11_75_3
#print axioms fibreQ11_75_5
#print axioms rowsQ11_75
#print axioms seedQ11_75
#print axioms physicalSeedQ11_75
end CyclePilotCoreMargin
