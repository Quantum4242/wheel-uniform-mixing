import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=99, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_99 : Fin 15→ℕ := ![0x210dc8c82ddb5c298aa374449072b741818a18,0x1434edac0aea6ea29b913b1b464a04a0970a,0x1c0e44289054e8413a209028d1a8a8030ec29a,0x18e28e854370baeb7438624d440c70126112c,0x25a2a69390c05a302b2a501b494a9055ac5958,0x1092aad1342241748ad98d49125252d140daa0,0x2908adaa4471d50c20d750162a9332280d858,0x1caa851984105d3280d411c1516445214a9340,0x126c46228aab0146d89960065961842d52a748,0x120a082b42315230926548d960aa980b4e9b6a,0xd91801809389384b6642622e1845b55acb50a,0xa75d118021a5d825523085313093a2d50cac0,0x24104a648a35490dc4db85900940b2d5a05104,0x228286040290ed6d4740ad148242d7006d54e2,0x5a51a6b75060849ab6b30b114653212929844]
def tagsS6_99 (a : Fin 15) (j : ZMod 99) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_99 a) j
def weightsS6_99 : Fin 15→ℤ := ![7821419332645444,5323061643788839,2116445251102328,5345103496948680,1788304855990749,13117113514822154,6292492042984206,1925011732823768,7517393127312145,31647651926886426,9621361357382172,2807278677690132,6739781045394902,21375379047087883,369242799945966]

theorem reflectS6_99 (a : Fin 15) (j : ZMod 99) :
    tagsS6_99 a (-j)=tagsS6_99 a j := by
  simp [tagsS6_99,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_99_3 : ∀ a (j : ZMod 99),
    ∑ l : Fin 3,tagsS6_99 a (j+(l:ℕ) • (33:ZMod 99))=0 := by
  intro a j
  unfold tagsS6_99
  apply fibre_from_period_raw (N:=99) (Q:=6) 3 (packedS6_99 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_99_11 : ∀ a (j : ZMod 99),
    ∑ l : Fin 11,tagsS6_99 a (j+(l:ℕ) • (9:ZMod 99))=0 := by
  intro a j
  unfold tagsS6_99
  apply fibre_from_period_raw (N:=99) (Q:=6) 3 (packedS6_99 a) 11 (by decide) (by decide)
  fin_cases a <;> decide +kernel

private theorem reS6_99_1 (a : Fin 15) : lsum 1 (fun r => (rawRe 99 1 3 (packedS6_99 a) r)^2) = (![324,81,49,529,100,36,16,196,36,225,169,64,1,9,9] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_99_1 (a : Fin 15) : lsum 1 (fun r => (rawIm 99 1 3 (packedS6_99 a) r)^2) = (![144,121,81,49,16,64,36,0,16,1,25,196,25,49,49] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_99_3 (a : Fin 15) : lsum 3 (fun r => (rawRe 99 3 3 (packedS6_99 a) r)^2) = (![114,51,369,443,226,396,38,588,306,99,379,54,171,3,387] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_99_3 (a : Fin 15) : lsum 3 (fun r => (rawIm 99 3 3 (packedS6_99 a) r)^2) = (![102,51,81,59,38,32,66,216,6,11,19,66,75,147,19] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_99_9 (a : Fin 15) : lsum 9 (fun r => (rawRe 99 9 3 (packedS6_99 a) r)^2) = (![118,273,177,337,266,174,108,568,124,101,371,110,149,259,157] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_99_9 (a : Fin 15) : lsum 9 (fun r => (rawIm 99 9 3 (packedS6_99 a) r)^2) = (![82,25,49,81,54,18,56,76,40,69,51,74,37,107,93] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_99_11 (a : Fin 15) : lsum 11 (fun r => (rawRe 99 11 3 (packedS6_99 a) r)^2) = (![156,139,147,321,76,192,290,40,240,219,79,172,53,227,333] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_99_11 (a : Fin 15) : lsum 11 (fun r => (rawIm 99 11 3 (packedS6_99 a) r)^2) = (![64,83,123,161,120,60,14,52,44,59,47,80,77,59,117] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_99_33 (a : Fin 15) : lsum 33 (fun r => (rawRe 99 33 3 (packedS6_99 a) r)^2) = (![144,171,269,205,208,240,170,224,240,147,191,242,167,255,207] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_99_33 (a : Fin 15) : lsum 33 (fun r => (rawIm 99 33 3 (packedS6_99 a) r)^2) = (![44,51,85,93,76,108,70,60,76,51,87,62,47,55,71] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

private theorem reS6_99_99 (a : Fin 15) : lsum 99 (fun r => (rawRe 99 99 3 (packedS6_99 a) r)^2) = (![240,225,219,207,168,168,186,192,216,165,189,210,213,237,189] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel
private theorem imS6_99_99 (a : Fin 15) : lsum 99 (fun r => (rawIm 99 99 3 (packedS6_99 a) r)^2) = (![52,57,59,63,76,76,70,68,60,77,69,62,61,53,69] : Fin 15 → ℤ) a := by
  fin_cases a <;> decide +kernel

theorem rowsS6_99 (v : ℕ) (hv : v∈(99:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_99 weightsS6_99 = 2*aggregate v (scaledTarget (N:=99) 1 3 123807039852805794 2) ∧ fastSum6Total v tagsS6_99 weightsS6_99=0 := by
  unfold tagsS6_99
  apply rows_from_squares v hv 3 packedS6_99 weightsS6_99 3 _ (by decide)
  all_goals
    have hh : (99:ℕ).divisors={1,3,9,11,33,99} := by decide +kernel
    rw [hh] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold weightedSquares
  all_goals simp only [ite_true,ite_false,Bool.false_eq_true]
  all_goals simp only [reS6_99_1,imS6_99_1,reS6_99_3,imS6_99_3,reS6_99_9,imS6_99_9,reS6_99_11,imS6_99_11,reS6_99_33,imS6_99_33,reS6_99_99,imS6_99_99]
  all_goals decide +kernel

def seed99 : CoreMarginLaw 99 (TwirlIndex 99 (Fin 15) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=99) (J:=Fin 15) (by decide) (by decide) (by decide) 
    tagsS6_99 weightsS6_99 1 3 123807039852805794 (by decide) (by decide) reflectS6_99
  · intro a p hp hd j
    have he : p∣3^2*11^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_99_3 a j
    · have hp11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_99_11 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_99 v hv).1
  · intro v hv
    exact (rowsS6_99 v hv).2
  · decide +kernel

theorem margin99 : HasMargin 99 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed99 _ (by decide))

#print axioms seed99
#print axioms margin99
end CyclePilotMixedStartGrid
