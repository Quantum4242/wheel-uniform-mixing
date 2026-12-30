import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=117, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_117 : Fin 15→ℕ := ![0xcc001a8a3435424c444206371aa4cb098cc25da1260a,0x8810424576882b02d06125a2d8915ad24ec6c20ea298,0x69068562a0d0120948c460ba8a8618e2625864562490,0xa5a5a32d22c56136a704ad284352dadd4d9160461ac4,0x14971150c7299029442005253426c911010366146982c,0x6a8dc4c82e0a8b2140c322c90d218b218a0a040990dc,0xa241326020b803610b1c4086d9a1a565a42a434ab118,0x23648a2c0914eb66c2d42109425444a174b155093a90,0xc886a35b6dd64922980500a02a3407496a5a9b8cd82c,0x6d369ac864a22d88889a0826609618d12e436369102c,0x1402526dc0cb70b6aa144a08b018d2b19904691b63008,0x15aa902da2008628eaac46d405852394586da4a41b6cc,0x9b41c2d2a15a51aa244972892d0c08c4321744ac561a,0x10495a0e55191036dd42d09172a800414b0342c72c6c0,0x11c8ea682a9a040055819a01482b15663251622622128]
def tagsS6_117 (a : Fin 15) (j : ZMod 117) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_117 a) j
def weightsS6_117 : Fin 15→ℤ := ![4004846407589930,11230800568906879,30225091543818092,27144626677286986,27245968107179304,15515208423312308,1760792840797630,30071084387932509,17160439088251324,20647271005246091,14605061394690262,42211905879148883,34289717210313590,618057076161703,5599103586857133]

theorem reflectS6_117 (a : Fin 15) (j : ZMod 117) :
    tagsS6_117 a (-j)=tagsS6_117 a j := by
  simp [tagsS6_117,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_117_3 : ∀ a (j : ZMod 117),
    ∑ l : Fin 3,tagsS6_117 a (j+(l:ℕ) • (39:ZMod 117))=0 := by
  intro a j
  unfold tagsS6_117
  apply fibre_from_period_raw (N:=117) (Q:=6) 3 (packedS6_117 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_117_13 : ∀ a (j : ZMod 117),
    ∑ l : Fin 13,tagsS6_117 a (j+(l:ℕ) • (9:ZMod 117))=0 := by
  intro a j
  unfold tagsS6_117
  apply fibre_from_period_raw (N:=117) (Q:=6) 3 (packedS6_117 a) 13 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reS6_117_1 (a : Fin 15) : lsum 1 (fun r => (rawRe 117 1 3 (packedS6_117 a) r)^2) = (![81,144,4,9,289,9,0,0,625,121,16,441,49,256,0] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_117_1 (a : Fin 15) : lsum 1 (fun r => (rawIm 117 1 3 (packedS6_117 a) r)^2) = (![361,4,16,225,9,25,100,100,1,49,4,1,25,484,100] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_117_3 (a : Fin 15) : lsum 3 (fun r => (rawRe 117 3 3 (packedS6_117 a) r)^2) = (![51,264,114,9,419,27,486,600,211,43,48,363,19,166,6] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_117_3 (a : Fin 15) : lsum 3 (fun r => (rawIm 117 3 3 (packedS6_117 a) r)^2) = (![163,4,22,81,99,51,34,36,67,147,4,3,179,194,146] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_117_9 (a : Fin 15) : lsum 9 (fun r => (rawRe 117 9 3 (packedS6_117 a) r)^2) = (![107,126,98,205,163,309,342,202,197,59,218,629,69,120,134] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_117_9 (a : Fin 15) : lsum 9 (fun r => (rawIm 117 9 3 (packedS6_117 a) r)^2) = (![123,34,86,45,91,205,26,54,37,75,110,21,117,156,82] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_117_13 (a : Fin 15) : lsum 13 (fun r => (rawRe 117 13 3 (packedS6_117 a) r)^2) = (![223,82,268,201,269,405,518,162,325,457,114,211,63,378,324] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_117_13 (a : Fin 15) : lsum 13 (fun r => (rawIm 117 13 3 (packedS6_117 a) r)^2) = (![143,70,104,105,45,45,98,30,53,113,46,99,71,94,104] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_117_39 (a : Fin 15) : lsum 39 (fun r => (rawRe 117 39 3 (packedS6_117 a) r)^2) = (![309,234,184,189,293,255,306,258,265,263,170,243,185,194,306] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_117_39 (a : Fin 15) : lsum 39 (fun r => (rawIm 117 39 3 (packedS6_117 a) r)^2) = (![93,46,84,85,85,63,78,86,41,87,46,99,65,62,94] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_117_117 (a : Fin 15) : lsum 117 (fun r => (rawRe 117 117 3 (packedS6_117 a) r)^2) = (![231,258,204,207,219,261,270,234,255,213,258,249,243,270,246] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_117_117 (a : Fin 15) : lsum 117 (fun r => (rawIm 117 117 3 (packedS6_117 a) r)^2) = (![79,70,88,87,83,69,66,78,71,85,70,73,75,66,74] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsS6_117 (v : ℕ) (hv : v∈(117:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_117 weightsS6_117 = 2*aggregate v (scaledTarget (N:=117) 1 3 282329974197492624 2) ∧ fastSum6Total v tagsS6_117 weightsS6_117=0 := by
  unfold tagsS6_117
  apply rows_from_squares v hv 3 packedS6_117 weightsS6_117 3 _ (by decide)
  all_goals
    have hh : (117:ℕ).divisors={1,3,9,13,39,117} := by decide +kernel
    rw [hh] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedSquares
  all_goals simp only [ite_true,ite_false,Bool.false_eq_true]
  all_goals simp only [reS6_117_1,imS6_117_1,reS6_117_3,imS6_117_3,reS6_117_9,imS6_117_9,reS6_117_13,imS6_117_13,reS6_117_39,imS6_117_39,reS6_117_117,imS6_117_117]
  all_goals decide +kernel

def seed117 : CoreMarginLaw 117 (TwirlIndex 117 (Fin 15) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=117) (J:=Fin 15) (by decide) (by decide) (by decide) 
    tagsS6_117 weightsS6_117 1 3 282329974197492624 (by decide) (by decide) reflectS6_117
  · intro a p hp hd j
    have he : p∣3^2*13^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_117_3 a j
    · have hp13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_117_13 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_117 v hv).1
  · intro v hv
    exact (rowsS6_117 v hv).2
  · decide +kernel

theorem margin117 : HasMargin 117 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed117 _ (by decide))

#print axioms seed117
#print axioms margin117
end CyclePilotMixedStartGrid
