import CyclePilotSixthCertificate
import CyclePilotSquarefreeAxis

/-! C15 certificate, transcribed from the exact integer phase archive. -/
namespace CyclePilotSixthCertificate
open Finset
def tag15 : ZMod 15 → Fin 4 → ZMod 6 := fun x =>
  (![![2,0,0,0],
  ![1,1,5,1],
  ![1,5,1,0],
  ![0,0,5,1],
  ![0,5,0,0],
  ![5,0,0,0],
  ![5,0,1,5],
  ![5,1,0,5],
  ![5,1,0,5],
  ![5,0,1,5],
  ![5,0,0,0],
  ![0,5,0,0],
  ![0,0,5,1],
  ![1,5,1,0],
  ![1,1,5,1]] : Fin 15 → Fin 4 → ZMod 6) ⟨x.val,ZMod.val_lt x⟩
def phase15 : Fin 7 → Fin 4 → ZMod 6 := ![![0,0,0,0],![0,3,0,0],![1,0,0,1],![0,4,2,0],![5,1,0,2],![5,4,5,1],![1,4,1,2]]
def weight15 : Fin 7 → ℤ := ![1613,6687,4458,5944,4458,4458,4458]

theorem hs15 : ∀ j,tag15 (-j)=tag15 j := by decide
theorem hf15_three : ∀ j : ZMod 15, ∑ l : Fin 3,tag15 (j+(l:ℕ) • (5:ZMod 15))=0 := by decide
theorem hf15_five : ∀ j : ZMod 15, ∑ l : Fin 5,tag15 (j+(l:ℕ) • (3:ZMod 15))=0 := by decide
theorem row15 : ∀ h : ZMod 15,h≠0→ row tag15 phase15 weight15 324 h=0 := by decide

theorem finiteUniform15 :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T,0<t) ∧
      (∀ t ∈ T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod 15,(T.map (fun t => w t * Complex.normSq
        (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum=1/15 := by
  apply finiteUniform_integer_certificate (N := 15) (d := 4) (J := Fin 7)
    (by decide) tag15 phase15 weight15 324 hs15
  · intro p hp hd j
    have he : p∣3*5 := hd
    rcases hp.dvd_mul.mp he with h3|h5
    · have hp3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 h3
      subst p
      exact hf15_three j
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 h5
      subst p
      exact hf15_five j
  · intro j hj
    exact False.elim (CyclePilotAxis.odd_eigenvalue_ne_zero (by decide : Odd 15) j hj)
  · decide
  · decide
  · decide
  · exact row15
#print axioms hs15
#print axioms hf15_three
#print axioms hf15_five
#print axioms row15
#print axioms finiteUniform15
end CyclePilotSixthCertificate
