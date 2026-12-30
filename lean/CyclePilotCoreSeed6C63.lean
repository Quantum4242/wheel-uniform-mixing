import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=63, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_63 : Fin 15→ℕ := ![0x2020a380032220c315954a40,
  0x65391c6d98e0013952695b50,
  0x710499a9306960b46b05c84a,
  0x6a5aac100549682b12b18710,
  0x254a8c8db4a186b8552d9000,
  0x76272d48db59aa246c50c56c,
  0x4ca6e060b44500811c8e2a5c,
  0x662b1982c3482e4b0c212052,
  0x94c2832ddaa04219014e2220,
  0xb722ad811c444015465058,
  0x44334b9036e140bb556c1168,
  0x91410d120a8ca48753264a54,
  0x249159894049a8c84c642882,
  0xaa90d472551985404589185c,
  0x7428200553008a1442502542]
def tags6_63 (a : Fin 15) (j : ZMod 63) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_63 a) j
def weights6_63 : Fin 15→ℤ := ![60032227413333215,
  15156084004862735,
  55792435267060608,
  587304777570478300,
  29005888839140776,
  85719675046253968,
  1571727173778904352,
  638778225498237820,
  470780126364188766,
  633170437953505793,
  500775532177886555,
  1181708488464889946,
  92136480358329422,
  308216149632361590,
  658371520600754574]

theorem reflect6_63 (a : Fin 15) (j : ZMod 63) :
    tags6_63 a (-j)=tags6_63 a j := by
  simp [tags6_63,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_63_3 : ∀ a (j : ZMod 63),
    ∑ l : Fin 3,tags6_63 a (j+(l:ℕ) • (21:ZMod 63))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_63_7 : ∀ a (j : ZMod 63),
    ∑ l : Fin 7,tags6_63 a (j+(l:ℕ) • (9:ZMod 63))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_63 (v : ℕ) (hv : v∈(63:ℕ).divisors) :
    5*fastDiff6Total v tags6_63 weights6_63 =
      2*aggregate v (scaledTarget (N:=63) 2 5 6888675222970188420 2) ∧
        fastSum6Total v tags6_63 weights6_63=0 := by
  have hh : (63:ℕ).divisors={1,3,7,9,21,63} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_63 : CoreMarginLaw 63 (TwirlIndex 63 (Fin 15) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=63) (J:=Fin 15) (by decide) (by decide) (by decide)
    tags6_63 weights6_63 2 5 6888675222970188420 (by decide) (by decide) reflect6_63
  · intro a p hp hd j
    have he : p∣3^2*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibre6_63_3 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_63_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_63 v hv).1
  · intro v hv
    exact (rows6_63 v hv).2
  · decide +kernel

theorem physicalSeed6_63 : CyclePilotRadical.residueLaw (2*63) :=
  seed6_63.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_63
#print axioms fibre6_63_3
#print axioms fibre6_63_7
#print axioms rows6_63
#print axioms seed6_63
#print axioms physicalSeed6_63
end CyclePilotCoreMargin
