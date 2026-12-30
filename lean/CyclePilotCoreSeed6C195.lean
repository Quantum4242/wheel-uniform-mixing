import CyclePilotCoreMarginCertificate
import CyclePilotCoreMarginPhysical
import CyclePilotPackedOdd

/-! Exact sixth-root core margin for m=195, δ=2/5.
This uses the corrected distinguished index m/3, with both phase signs.
All data legality and finite aggregate identities are checked by ordinary
Lean kernel reduction; no trigonometric numerical bounds. -/
noncomputable section
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000

def packed6_195 : Fin 19→ℕ := ![0x441804d82cb680cc96580da5841b0a0aaa04d50c62c0a2680065808350950a080cca9a368,
  0xac8851a9195c94b68c6642a224c065155b596950d0b6a854ac82ea46a7406d38e92c9314,
  0x28a42418640b296150cb6184e2b2a48348aa5d61d3538e80ea66921928311c923b0526454c,
  0x29b52a088ab760209065b4402554084344d950359a2b8152e34128d80dc88824c9120c870c,
  0x5628069620a682da88a71866a49964ca1d25b4d870a4d114d4ed718205754b208c460885a,
  0x1c6a14d16d46cb2e036001555452c9136e056c29b2aba558185689456810a88dc6a049569a,
  0x411da6db2025321a35414a52c05da6aa2132364855ca0144030b28c551a90b2d82d252722,
  0x14ae910b289ae908c90032160c8610159518d0aa191db2975271225aa5969d49b71c14c954,
  0x210d32046ccb0011db5132b70b84515111951c6cb4c16d214900a0a8a44b2350864215956c,
  0x1580c6d86457212a184924a4c594b129a6961d4e10d18927595631516e285da9b8e0354a20,
  0xdb4b8d5b2d46934189c64509b41911165a65d0e284288145314530c0c39048ab9598e3308,
  0x15401126618c31148842e349914d4e5a23252b10140a4d114315a54ae82cc5684eaae1918,
  0x3085224168114283a58293224a1166596c2907407004ec4227018c28c92d21018c5a9a614,
  0x297034ea441120a932e288334b60051c355a138cd8d9a2135508a7542054a80aa92d0206a4,
  0x2536572c710a2ab68249b5a52ab418ad6ed714b5ba880a56eb894ad01292951126806c3b42,
  0x1388a4ca70b681809b210eb72caa8b0432db5535165db1d26d46a16260b8ac0c822225a322,
  0x11b220884ed2d38ea6e58a592560014200432028a52821a46d945960488b18a698ca4a235c,
  0x2ba0d8c56eda2180454b49885826bae255a0a11624a16952c800bb52a4b46c6a36a914ca68,
  0x144c048a42365380944c4a29418242c0962a53264060043120900b217144924e102dac4900]
def tags6_195 (a : Fin 19) (j : ZMod 195) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packed6_195 a) j
def weights6_195 : Fin 19→ℤ := ![27335863521958942604798162162,
  526815690295538282807277528903,
  2941462095673992590656979493853,
  645427509259456202677163268313,
  103413058357308692569918133140,
  198749869373337969177776015825,
  237455857215093677798627262959,
  755609068916029652665895972202,
  2305552531522306020748155104450,
  1105375192718532220423103037633,
  1487146842424935375976725760664,
  2189396885654182554850913166610,
  2220991239743973824049329981693,
  1448237691925719386364016919698,
  1352771879239738072280952691251,
  1242131201411247049135570861880,
  911724884241143682194610656993,
  18706052692644402349131383354,
  2617210451575189055358465435157]

theorem reflect6_195 (a : Fin 19) (j : ZMod 195) :
    tags6_195 a (-j)=tags6_195 a j := by
  simp [tags6_195,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibre6_195_3 : ∀ a (j : ZMod 195),
    ∑ l : Fin 3,tags6_195 a (j+(l:ℕ) • (65:ZMod 195))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_195_5 : ∀ a (j : ZMod 195),
    ∑ l : Fin 5,tags6_195 a (j+(l:ℕ) • (39:ZMod 195))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem fibre6_195_13 : ∀ a (j : ZMod 195),
    ∑ l : Fin 13,tags6_195 a (j+(l:ℕ) • (15:ZMod 195))=0 := by
  intro a
  fin_cases a <;> decide +kernel

theorem rows6_195 (v : ℕ) (hv : v∈(195:ℕ).divisors) :
    5*fastDiff6Total v tags6_195 weights6_195 =
      2*aggregate v (scaledTarget (N:=195) 2 5 22335513865762327654689410836740 2) ∧
        fastSum6Total v tags6_195 weights6_195=0 := by
  have hh : (195:ℕ).divisors={1,3,5,13,15,39,65,195} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed6_195 : CoreMarginLaw 195 (TwirlIndex 195 (Fin 19) (Fin 2)) (2/5) 6 := by
  apply sixthCore (N:=195) (J:=Fin 19) (by decide) (by decide) (by decide)
    tags6_195 weights6_195 2 5 22335513865762327654689410836740 (by decide) (by decide) reflect6_195
  · intro a p hp hd j
    have he : p∣3^1*5^1*13^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · rcases hp.dvd_mul.mp h₁ with h₁|h₂
      · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
        subst p
        exact fibre6_195_3 a j
      · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow h₂)
        subst p
        exact fibre6_195_5 a j
    · have hp13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibre6_195_13 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rows6_195 v hv).1
  · intro v hv
    exact (rows6_195 v hv).2
  · decide +kernel

theorem physicalSeed6_195 : CyclePilotRadical.residueLaw (2*195) :=
  seed6_195.physical (by decide) (by decide) (by norm_num)

#print axioms reflect6_195
#print axioms fibre6_195_3
#print axioms fibre6_195_5
#print axioms fibre6_195_13
#print axioms rows6_195
#print axioms seed6_195
#print axioms physicalSeed6_195
end CyclePilotCoreMargin
