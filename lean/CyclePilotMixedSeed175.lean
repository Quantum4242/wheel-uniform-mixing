import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=175, q=11, margin 2/5.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedQ11_175 : Fin 12→ℕ := ![0x874005353a8aa1101097469063939447832198a271402781471593985765962477230003a39a584979662544,0x410950972248287263183778237412496a280828a55247197586337903449a7a04680350071a8a145110986a,0x87a8a597972a0479316a30457a2232014989a71704319568632496371306543151883084444a576221702932,0x7a154312492077847009a61630a634300394828892593514a54554949872a2725595611630213280a8216761,0x3688a2467a5046327a12996a200555460a3953665736818135a293229141842852438171594875619769a24,0x80179907209840348a72800a6a4184337571772904a5139336525822647aa74139562068153690415a023983,0x80850129248779117110a1991a464507348494387545a728173005a996977116804733a6033152a2a6326899,0x700156790683a86244883701a4a72988200292646094a5143763028351849934610133aa674695a4697a3953,0x1795766407177a8a87a35042462022880458215066a310a27a183a7399a36527969349a5961a161234077182,0x9932663241584252670104763a520813187164887a8a08a62749470226a82930805a5325447497599aa18400,0x63514087a141995560276491aa7366a52762338884a9927104667788734278431a01810056176a274399449,0x34831a3406347a6682a44a51496677918a91408719942190086867a5073789191510a725690352387532a706]
def tagsQ11_175 (a : Fin 12) (j : ZMod 175) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_175 a) j
def weightsQ11_175 : Fin 12→ℤ := ![445553541342772,11436729979268,477724376373447,695327151490729,317935364478337,671287370498757,494540778859578,330262839246627,556166920057749,126405451780077,415210364842275,75447010600159]

theorem reflectQ11_175 (a : Fin 12) (j : ZMod 175) :
    tagsQ11_175 a (-j)=tagsQ11_175 a j := by
  simp [tagsQ11_175,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_175_5 : ∀ a (j : ZMod 175),
    ∑ l : Fin 5,tagsQ11_175 a (j+(l:ℕ) • (35:ZMod 175))=0 := by
  intro a j
  unfold tagsQ11_175
  apply fibre_from_period_raw (N:=175) (Q:=11) 4 (packedQ11_175 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_175_7 : ∀ a (j : ZMod 175),
    ∑ l : Fin 7,tagsQ11_175 a (j+(l:ℕ) • (25:ZMod 175))=0 := by
  intro a j
  unfold tagsQ11_175
  apply fibre_from_period_raw (N:=175) (Q:=11) 4 (packedQ11_175 a) 7 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reQ11_175_1 (a : Fin 12) : histScalarBucket 175 11 1 4 (packedQ11_175 a) false = (![1418,1462,1022,582,1154,626,1242,1330,1198,1022,1506,846] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imQ11_175_1 (a : Fin 12) : histScalarBucket 175 11 1 4 (packedQ11_175 a) true = (![43,395,571,-265,835,439,-177,-837,-441,-430,43,-353] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_175_5 (a : Fin 12) : histScalarBucket 175 11 5 4 (packedQ11_175 a) false = (![1410,1762,2070,1322,1674,1938,1938,1498,1410,1542,1278,1322] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imQ11_175_5 (a : Fin 12) : histScalarBucket 175 11 5 4 (packedQ11_175 a) true = (![-405,-163,-141,-845,1157,277,475,123,79,-86,-31,-163] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_175_7 (a : Fin 12) : histScalarBucket 175 11 7 4 (packedQ11_175 a) false = (![1466,2434,1378,1510,1774,2522,1202,2038,1070,2170,1774,1554] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imQ11_175_7 (a : Fin 12) : histScalarBucket 175 11 7 4 (packedQ11_175 a) true = (![-657,-393,47,399,575,113,399,-965,-239,432,-129,-107] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_175_25 (a : Fin 12) : histScalarBucket 175 11 25 4 (packedQ11_175 a) false = (![1514,1866,1910,1778,1470,1822,1822,1998,1778,1778,1338,1382] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imQ11_175_25 (a : Fin 12) : histScalarBucket 175 11 25 4 (packedQ11_175 a) true = (![-191,-191,139,-257,183,-37,51,513,-235,-26,249,29] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_175_35 (a : Fin 12) : histScalarBucket 175 11 35 4 (packedQ11_175 a) false = (![1402,2238,1798,1534,1754,1930,1622,1842,1710,1798,2062,1754] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imQ11_175_35 (a : Fin 12) : histScalarBucket 175 11 35 4 (packedQ11_175 a) true = (![5,115,-17,-61,291,5,335,-215,-193,16,-61,-171] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reQ11_175_175 (a : Fin 12) : histScalarBucket 175 11 175 4 (packedQ11_175 a) false = (![1750,1750,1750,1750,1750,1750,1750,1750,1750,1750,1750,1750] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imQ11_175_175 (a : Fin 12) : histScalarBucket 175 11 175 4 (packedQ11_175 a) true = (![23,23,-21,1,-65,45,1,23,-21,12,-21,1] : Fin 12 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsQ11_175 (v : ℕ) (hv : v∈(175:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_175 weightsQ11_175 = aggregate v (scaledTarget (N:=175) 2 5 4617297899549775 10) ∧ scalarFastTotal v Neg.neg tagsQ11_175 weightsQ11_175=0 := by
  unfold tagsQ11_175
  rw [scalarDiffTotal_hist v hv,scalarSumTotal_hist v hv]
  have hh : (175:ℕ).divisors={1,5,7,25,35,175} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedHistScalar
  all_goals simp only [reQ11_175_1,imQ11_175_1,reQ11_175_5,imQ11_175_5,reQ11_175_7,imQ11_175_7,reQ11_175_25,imQ11_175_25,reQ11_175_35,imQ11_175_35,reQ11_175_175,imQ11_175_175]
  all_goals decide +kernel

def seed175 : CoreMarginLaw 175 (TwirlIndex 175 (Fin 12) (NonzeroScalar 11)) (2/5) 1 := by
  apply unmarkedScalarCore (N:=175) (Q:=11) (J:=Fin 12) (by decide) (by decide) (by decide) 
    tagsQ11_175 weightsQ11_175 2 5 4617297899549775 (by decide) (by decide) reflectQ11_175
  · intro a p hp hd j
    have he : p∣5^2*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ11_175_5 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_175_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_175 v hv).1
  · intro v hv
    exact (rowsQ11_175 v hv).2

theorem margin175 : HasMargin 175 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed175 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

theorem seed175_root (a : TwirlIndex 175 (Fin 12) (NonzeroScalar 11)) (i : ZMod 175) :
    11 • Additive.ofMul (seed175.phase a i)=0 := by
  apply Additive.toMul.injective
  change (ZMod.toCircle (twirlTag scalarCoeff tagsQ11_175 a i))^11=1
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

#print axioms seed175
#print axioms margin175
#print axioms seed175_root
end CyclePilotMixedStartGrid
