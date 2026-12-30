import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=25, q=11, margin 2/5.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedQ11_25 : Fin 6→ℕ := ![0x782428591a640,0xa5266907135a4,0x52054a73968a5,0x25978a6a12036,0x6058a219a8735,0x201084a359a73]
def tagsQ11_25 (a : Fin 6) (j : ZMod 25) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_25 a) j
def weightsQ11_25 : Fin 6→ℤ := ![80,114,46,107,69,112]

theorem reflectQ11_25 (a : Fin 6) (j : ZMod 25) :
    tagsQ11_25 a (-j)=tagsQ11_25 a j := by
  simp [tagsQ11_25,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_25_5 : ∀ a (j : ZMod 25),
    ∑ l : Fin 5,tagsQ11_25 a (j+(l:ℕ) • (5:ZMod 25))=0 := by
  intro a j
  unfold tagsQ11_25
  apply fibre_from_period_raw (N:=25) (Q:=11) 4 (packedQ11_25 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsQ11_25 (v : ℕ) (hv : v∈(25:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_25 weightsQ11_25 = aggregate v (scaledTarget (N:=25) 2 5 528 10) ∧ scalarFastTotal v Neg.neg tagsQ11_25 weightsQ11_25=0 := by
  have hh : (25:ℕ).divisors={1,5,25} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  all_goals decide +kernel

def seed25 : CoreMarginLaw 25 (TwirlIndex 25 (Fin 6) (NonzeroScalar 11)) (2/5) 1 := by
  apply unmarkedScalarCore (N:=25) (Q:=11) (J:=Fin 6) (by decide) (by decide) (by decide) 
    tagsQ11_25 weightsQ11_25 2 5 528 (by decide) (by decide) reflectQ11_25
  · intro a p hp hd j
    have he : p∣5^2 := hd
    have hp' := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow he)
    subst p
    exact fibreQ11_25_5 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_25 v hv).1
  · intro v hv
    exact (rowsQ11_25 v hv).2

theorem margin25 : HasMargin 25 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed25 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

theorem seed25_root (a : TwirlIndex 25 (Fin 6) (NonzeroScalar 11)) (i : ZMod 25) :
    11 • Additive.ofMul (seed25.phase a i)=0 := by
  apply Additive.toMul.injective
  change (ZMod.toCircle (twirlTag scalarCoeff tagsQ11_25 a i))^11=1
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

#print axioms seed25
#print axioms margin25
#print axioms seed25_root
end CyclePilotMixedStartGrid
