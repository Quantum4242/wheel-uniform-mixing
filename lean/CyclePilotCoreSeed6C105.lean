import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=105, δ=17/50.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_105 : Fin 19→ℕ := ![0x220049142175d25352349144d29436a69a709844,
  0x3ae92ccad08e9449748b0a4290c14ab3226cd422,
  0x252da44882b022436eb00146c85888581224ca1c,
  0x30182938eda6062934169594468b4c9a8d4508c0,
  0x45095529430c9954140208aedb5d6152e1220ac4,
  0x526328946c4d370591566155131c823661160928,
  0x294352c42260bae246890ab2a102a6d0200d9842,
  0x16996da16316b15a013a83ac98656940d1818b20,
  0x54548d5b5b149445894465159ae585a80564a562,
  0x5a1501a11169ab5c148aa268b1196eb9514c302a,
  0x35d08285970d650b2482cad22dca6106434c4c0,
  0x1428a5b2ab4a26426cc2a420b66160034c001498,
  0x56d28d2622543b410db42a12b40914236174c022,
  0x1544a92acd6d206828c02051d9084e5821b2a758,
  0x34aa4098e212a1424084a961db2db21a18664068,
  0x54642e014468a4908c909d81c2ab35196016d8d2,
  0x1aa440921b940088863b44b0089b8a5540754360,
  0x48971b051b490a32686a5b6a46a40474bb60858,
  0x372d0694cd20465070ab40602a1c04ba4531a108]
def tags6_105 (a : Fin 19) (j : ZMod 105) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_105 a) j
def weights6_105 : Fin 19→ℤ := ![21070582643336757389042927,
  1260528723828252315429006961,
  1031005726034677597355987987,
  329131343420012183720981751,
  304168482178628607565544431,
  674144799678809853479127994,
  206117467036055970337819135,
  1010271452884058818192333004,
  1433787097156154438761289887,
  990695052677832855014187350,
  696805846027097923127854597,
  288057768838356275788715292,
  2051377622973641544310938651,
  340513640537313552201940484,
  593537969729289001926667428,
  1301782148202509362652134771,
  96988158958432638724665825,
  108822003573678351158381284,
  161993467718496126087308391]

theorem reflect6_105 (a : Fin 19) (j : ZMod 105) :
    tags6_105 a (-j)=tags6_105 a j := by
  simp [tags6_105,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_105_3 : ∀ a (j : ZMod 105),
    ∑ l : Fin 3,tags6_105 a (j+(l:ℕ) • (35:ZMod 105))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_105_5 : ∀ a (j : ZMod 105),
    ∑ l : Fin 5,tags6_105 a (j+(l:ℕ) • (21:ZMod 105))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_105_7 : ∀ a (j : ZMod 105),
    ∑ l : Fin 7,tags6_105 a (j+(l:ℕ) • (15:ZMod 105))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_105 (v : ℕ) (hv : v∈(105:ℕ).divisors) :
    50*fastDiff6Total v tags6_105 weights6_105 =
      2*aggregate v (scaledTarget (N:=105) 17 50 12900799354096634173223928150 2) ∧
        fastSum6Total v tags6_105 weights6_105=0 := by
  have hh : (105:ℕ).divisors={1,3,5,7,15,21,35,105} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_105 : CoreMarginLaw 105 (TwirlIndex 105 (Fin 19) (Fin 2)) (17/50) 6 := by
  apply sixthCore (N:=105) (J:=Fin 19) (by decide) (by decide) (by decide)
    tags6_105 weights6_105 17 50 12900799354096634173223928150 (by decide) (by decide) reflect6_105
  · intro a p hp hd j
    have he : p∣3^1*5^1*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · rcases hp.dvd_mul.mp h₁ with h₁|h₂
      · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
        subst p
        exact fibre6_105_3 a j
      · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
        subst p
        exact fibre6_105_5 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_105_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_105 v hv).1
  · intro v hv
    exact (rows6_105 v hv).2
  · decide +kernel

theorem physicalSeed6_105 : CyclePilotRadical.residueLaw (2*105) :=
  seed6_105.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_105
#print axioms fibre6_105_3
#print axioms fibre6_105_5
#print axioms fibre6_105_7
#print axioms rows6_105
#print axioms seed6_105
#print axioms physicalSeed6_105
end CyclePilotCoreMargin
