import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=165, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_165 : Fin 19→ℕ := ![0xe2ac395c8cbb4daac0230da49b92c6446ea80822072075cb2db5461b304940,
  0x14c34112ca5da282922d0ac4a88b582698691296a2a4204828b9001088d0b1a,
  0x1006442054888a2423b5420c525062b5d300b2c42ba4126001ba8b51c32d6d4,
  0xea6551258c24c488350915488a31166a6141186294a0a5880d2595215488c0,
  0x8aa8468d091084a95a0989556801b324215a91b4a52a704acd00d2d19552dc,
  0x8d5422e1b286244c56cb0592818ab90b2e14818ada28013510a156c042a490,
  0x9a86426b35222c8ab8157411208d062836d81c8a25543510a436216c8eab10,
  0x11d62b0e12806c39156502d80ac4800652902e32ca0a26c561caab60896ba5c,
  0x19ac9083202905318a2508c4acb6505a44d51551364d8ccb538da690925468,
  0x16b86a0c04988931528ac3282096a42a066a6a88eb884a9326996100b0e18a4,
  0x298a4a8584184064a8cb8d8811248715324859a9535b74b09910db6a8e4684,
  0x16d7455126838a47412e365562474d70a2c22498d912514310a56da586aa810,
  0x1d251415a2191d0c1658309aa80148c044251d4ab72b04a90509484865c894,
  0x11ba2c90a4aa305963484acd8a3a1092988548c96bb2340075068150b908b6a,
  0x12445db688108d296d55c88134a9080e336c84d6aa0c108368961a6c4a130c4,
  0xdba986a90a881a6458082d8a03a6828109994b8db00328d71866111c40b09c,
  0x112a8b053218289892a9922890248ba4cb55a2d4ac955a190a04a831850392c,
  0x14385144b8dc841319724b6b64536405a8503606d82c5a03ad420a2846e0ada,
  0xedb657552048aa60542a61426c0e9a6845548ba8ca2a86948304b68b443560]
def tags6_165 (a : Fin 19) (j : ZMod 165) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_165 a) j
def weights6_165 : Fin 19→ℤ := ![34639442263326292349569191762,
  143236831646151337037346679393,
  664137167279098103966146783637,
  568887542352628284822631227022,
  64717571254819431972191830835,
  163549479220491425997698312508,
  136038495090730862385220608236,
  801328301787305373156484585769,
  1848026273228762484116166944193,
  549204154236129495035782746189,
  3136585969553344821152925694523,
  176136303774737768747726336420,
  967417898009708525871948709828,
  187143513691957354935811318579,
  2028901933322252721447013825612,
  815798428239346489631622633849,
  86199407375890135611825891411,
  1015739771864830159325162002315,
  2302927938199739856153118730829]

theorem reflect6_165 (a : Fin 19) (j : ZMod 165) :
    tags6_165 a (-j)=tags6_165 a j := by
  simp [tags6_165,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_165_3 : ∀ a (j : ZMod 165),
    ∑ l : Fin 3,tags6_165 a (j+(l:ℕ) • (55:ZMod 165))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_165_5 : ∀ a (j : ZMod 165),
    ∑ l : Fin 5,tags6_165 a (j+(l:ℕ) • (33:ZMod 165))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_165_11 : ∀ a (j : ZMod 165),
    ∑ l : Fin 11,tags6_165 a (j+(l:ℕ) • (15:ZMod 165))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_165 (v : ℕ) (hv : v∈(165:ℕ).divisors) :
    5*fastDiff6Total v tags6_165 weights6_165 =
      2*aggregate v (scaledTarget (N:=165) 2 5 15690616422391250923716394052910 2) ∧
        fastSum6Total v tags6_165 weights6_165=0 := by
  have hh : (165:ℕ).divisors={1,3,5,11,15,33,55,165} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_165 : CoreMarginLaw 165 (TwirlIndex 165 (Fin 19) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=165) (J:=Fin 19) (by decide) (by decide) (by decide)
    tags6_165 weights6_165 2 5 15690616422391250923716394052910 (by decide) (by decide) reflect6_165
  · intro a p hp hd j
    have he : p∣3^1*5^1*11^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · rcases hp.dvd_mul.mp h₁ with h₁|h₂
      · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
        subst p
        exact fibre6_165_3 a j
      · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
        subst p
        exact fibre6_165_5 a j
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_165_11 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_165 v hv).1
  · intro v hv
    exact (rows6_165 v hv).2
  · decide +kernel

theorem physicalSeed6_165 : CyclePilotRadical.residueLaw (2*165) :=
  seed6_165.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_165
#print axioms fibre6_165_3
#print axioms fibre6_165_5
#print axioms fibre6_165_11
#print axioms rows6_165
#print axioms seed6_165
#print axioms physicalSeed6_165
end CyclePilotCoreMargin
