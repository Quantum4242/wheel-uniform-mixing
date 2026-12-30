import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=45, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_45 : Fin 15→ℕ := ![0x14809b8684d46dc914,
  0xd55126c8536c0764,
  0xa330cb4b2cc044b1a,
  0x111aa58d8111289964,
  0xd0b18242a1d8420ec,
  0x155a5d724952a93358,
  0x10930b4518612612d2,
  0xc2a2ba298ea24ba9a,
  0x1570310c2928aa968,
  0x8524a808b1a4d8b24,
  0x4ca84098460a4d8c0,
  0x1b6cd10349b609158,
  0x11012c45a92201210a,
  0x5a896d554d355ad0,
  0x8811961d4e961c628]
def tags6_45 (a : Fin 15) (j : ZMod 45) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_45 a) j
def weights6_45 : Fin 15→ℤ := ![1674698587522888,
  9085251131862528,
  40382461015700874,
  31571196372951698,
  24737601145457416,
  15258390387951697,
  9131863131339023,
  34997854622300202,
  15976080546981894,
  66449681135438826,
  22994338045840562,
  15631165364838054,
  375728688068585,
  7233226569095586,
  32109967000613227]

theorem reflect6_45 (a : Fin 15) (j : ZMod 45) :
    tags6_45 a (-j)=tags6_45 a j := by
  simp [tags6_45,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_45_3 : ∀ a (j : ZMod 45),
    ∑ l : Fin 3,tags6_45 a (j+(l:ℕ) • (15:ZMod 45))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_45_5 : ∀ a (j : ZMod 45),
    ∑ l : Fin 5,tags6_45 a (j+(l:ℕ) • (9:ZMod 45))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_45 (v : ℕ) (hv : v∈(45:ℕ).divisors) :
    5*fastDiff6Total v tags6_45 weights6_45 =
      2*aggregate v (scaledTarget (N:=45) 2 5 327609503745963060 2) ∧
        fastSum6Total v tags6_45 weights6_45=0 := by
  have hh : (45:ℕ).divisors={1,3,5,9,15,45} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_45 : CoreMarginLaw 45 (TwirlIndex 45 (Fin 15) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=45) (J:=Fin 15) (by decide) (by decide) (by decide)
    tags6_45 weights6_45 2 5 327609503745963060 (by decide) (by decide) reflect6_45
  · intro a p hp hd j
    have he : p∣3^2*5^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibre6_45_3 a j
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_45_5 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_45 v hv).1
  · intro v hv
    exact (rows6_45 v hv).2
  · decide +kernel

theorem physicalSeed6_45 : CyclePilotRadical.residueLaw (2*45) :=
  seed6_45.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_45
#print axioms fibre6_45_3
#print axioms fibre6_45_5
#print axioms rows6_45
#print axioms seed6_45
#print axioms physicalSeed6_45
end CyclePilotCoreMargin
