import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=35, q=11, margin 2/5.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedQ11_35 : Fin 8→ℕ := ![0x5964a713925a067854,0x95a7a4341283160083,0x971290262348a0531a,0x16235a8375099a0115,0xa934689726680253a2,0xa59739361a49768020,0x65694a4a968410282a,0x7a2277a34314985365]
def tagsQ11_35 (a : Fin 8) (j : ZMod 35) : ZMod 11 :=
  CyclePilotPackedOdd.label 4 (packedQ11_35 a) j
def weightsQ11_35 : Fin 8→ℤ := ![338797,825491,259108,241170,92049,675612,81658,111947]

theorem reflectQ11_35 (a : Fin 8) (j : ZMod 35) :
    tagsQ11_35 a (-j)=tagsQ11_35 a j := by
  simp [tagsQ11_35,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreQ11_35_5 : ∀ a (j : ZMod 35),
    ∑ l : Fin 5,tagsQ11_35 a (j+(l:ℕ) • (7:ZMod 35))=0 := by
  intro a j
  unfold tagsQ11_35
  apply fibre_from_period_raw (N:=35) (Q:=11) 4 (packedQ11_35 a) 5 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreQ11_35_7 : ∀ a (j : ZMod 35),
    ∑ l : Fin 7,tagsQ11_35 a (j+(l:ℕ) • (5:ZMod 35))=0 := by
  intro a j
  unfold tagsQ11_35
  apply fibre_from_period_raw (N:=35) (Q:=11) 4 (packedQ11_35 a) 7 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsQ11_35 (v : ℕ) (hv : v∈(35:ℕ).divisors) :
    5*scalarFastTotal v id tagsQ11_35 weightsQ11_35 = aggregate v (scaledTarget (N:=35) 2 5 2625832 10) ∧ scalarFastTotal v Neg.neg tagsQ11_35 weightsQ11_35=0 := by
  have hh : (35:ℕ).divisors={1,5,7,35} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed35 : CoreMarginLaw 35 (TwirlIndex 35 (Fin 8) (NonzeroScalar 11)) (2/5) 1 := by
  apply unmarkedScalarCore (N:=35) (Q:=11) (J:=Fin 8) (by decide) (by decide) (by decide) 
    tagsQ11_35 weightsQ11_35 2 5 2625832 (by decide) (by decide) reflectQ11_35
  · intro a p hp hd j
    have he : p∣5^1*7^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreQ11_35_5 a j
    · have hp7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreQ11_35_7 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsQ11_35 v hv).1
  · intro v hv
    exact (rowsQ11_35 v hv).2

theorem margin35 : HasMargin 35 (1/3) ∅ :=
  (HasMargin.ofLaw (ofCore seed35 ∅ (by simp))).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

theorem seed35_root (a : TwirlIndex 35 (Fin 8) (NonzeroScalar 11)) (i : ZMod 35) :
    11 • Additive.ofMul (seed35.phase a i)=0 := by
  apply Additive.toMul.injective
  change (ZMod.toCircle (twirlTag scalarCoeff tagsQ11_35 a i))^11=1
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

#print axioms seed35
#print axioms margin35
#print axioms seed35_root
end CyclePilotMixedStartGrid
