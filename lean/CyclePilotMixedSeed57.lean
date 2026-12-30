import CyclePilotCoreUnmarkedCertificate
import CyclePilotCoreHasMargin
import CyclePilotCorePackedPeriod
import CyclePilotCorePackedSquares
import CyclePilotPackedOdd

/-! Finite exact row certificate at m=57, q=6, margin 1/3.
All label, weight and aggregate identities are kernel checked. -/
noncomputable section
namespace CyclePilotMixedStartGrid
open Finset CyclePilotCoreMargin CyclePilotCoreFiniteRetarget CyclePilotSixthCertificate CyclePilotCorePacked
set_option maxHeartbeats 8000000
set_option maxRecDepth 120000
def packedS6_57 : Fin 11→ℕ := ![0x89a409718920b4b940088,0x99a6246520d000aa811a,0x175429009101d8654556a0,0x26558e012a0c39055222d0,0x345c4424206ad818101aa2,0x20c24d16a0740a59629618,0xa05a8aa95709714b5cad2,0x42e00c960b81b64a142128,0x566a2ca68d28c8e5214910,0x540aa1503ac566941a28a,0x18e2402aaa96b3090e8852]
def tagsS6_57 (a : Fin 11) (j : ZMod 57) : ZMod 6 :=
  CyclePilotPackedOdd.label 3 (packedS6_57 a) j
def weightsS6_57 : Fin 11→ℤ := ![125412981,685402384,1283150972,1833808528,4861243472,288750465,4283239896,1831282336,871513718,687273144,1950679104]

theorem reflectS6_57 (a : Fin 11) (j : ZMod 57) :
    tagsS6_57 a (-j)=tagsS6_57 a j := by
  simp [tagsS6_57,CyclePilotPackedOdd.label,CyclePilotPackedOdd.distance_reflect]

theorem fibreS6_57_3 : ∀ a (j : ZMod 57),
    ∑ l : Fin 3,tagsS6_57 a (j+(l:ℕ) • (19:ZMod 57))=0 := by
  intro a j
  unfold tagsS6_57
  apply fibre_from_period_raw (N:=57) (Q:=6) 3 (packedS6_57 a) 3 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem fibreS6_57_19 : ∀ a (j : ZMod 57),
    ∑ l : Fin 19,tagsS6_57 a (j+(l:ℕ) • (3:ZMod 57))=0 := by
  intro a j
  unfold tagsS6_57
  apply fibre_from_period_raw (N:=57) (Q:=6) 3 (packedS6_57 a) 19 (by decide) (by decide)
  fin_cases a <;> decide +kernel

theorem rowsS6_57 (v : ℕ) (hv : v∈(57:ℕ).divisors) :
    3*fastDiff6Total v tagsS6_57 weightsS6_57 = 2*aggregate v (scaledTarget (N:=57) 1 3 18701757000 2) ∧ fastSum6Total v tagsS6_57 weightsS6_57=0 := by
  have hh : (57:ℕ).divisors={1,3,19,57} := by decide +kernel
  rw [hh] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  all_goals decide +kernel

def seed57 : CoreMarginLaw 57 (TwirlIndex 57 (Fin 11) (Fin 2)) (1/3) 6 := by
  apply sixthCore (N:=57) (J:=Fin 11) (by decide) (by decide) (by decide) 
    tagsS6_57 weightsS6_57 1 3 18701757000 (by decide) (by decide) reflectS6_57
  · intro a p hp hd j
    have he : p∣3^1*19^1 := hd
    rcases hp.dvd_mul.mp he with h₁|h₂
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow h₁)
      subst p
      exact fibreS6_57_3 a j
    · have hp19 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).1 (hp.dvd_of_dvd_pow h₂)
      subst p
      exact fibreS6_57_19 a j
  · decide +kernel
  · decide +kernel
  · intro v hv
    exact (rowsS6_57 v hv).1
  · intro v hv
    exact (rowsS6_57 v hv).2
  · decide +kernel

theorem margin57 : HasMargin 57 (1/3) ({10,14,16,20} : Finset ℤ) :=
  HasMargin.ofLaw (ofCore seed57 _ (by decide))

#print axioms seed57
#print axioms margin57
end CyclePilotMixedStartGrid
