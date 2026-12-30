import CyclePilotSixthCertificate
import CyclePilotSquarefreeAxis

/-! C12 exact certificate, transcribed from the private integer phase archive. -/
namespace CyclePilotSixthCertificate
open Finset
def tag12 : ZMod 12 → Fin 2 → ZMod 6 := fun x =>
  (![![2,0],
  ![0,2],
  ![1,0],
  ![0,0],
  ![5,0],
  ![0,4],
  ![4,0],
  ![0,4],
  ![5,0],
  ![0,0],
  ![1,0],
  ![0,2]] : Fin 12 → Fin 2 → ZMod 6) ⟨x.val,ZMod.val_lt x⟩
def phase12 : Fin 6 → Fin 2 → ZMod 6 := ![![0,0],
  ![1,1],
  ![2,1],
  ![3,1],
  ![5,1],
  ![2,0]]
def weight12 : Fin 6 → ℤ := ![133,486,816,486,486,266]

theorem hs12 : ∀ j,tag12 (-j)=tag12 j := by decide
theorem hf12_two : ∀ j : ZMod 12, ∑ l : Fin 2,tag12 (j+(l:ℕ) • (6:ZMod 12))=0 := by decide
theorem hf12_three : ∀ j : ZMod 12, ∑ l : Fin 3,tag12 (j+(l:ℕ) • (4:ZMod 12))=0 := by decide
theorem hz12_check : ∀ j : ZMod 12, j+6= -j → tag12 j=0 := by decide
theorem hz12 (j : ZMod 12) (hj : CyclePilotFourier.eigenvalue j=0) : tag12 j=0 := by
  have hf := CyclePilotProjection.eigenvalue_fibre_sum 2 Nat.prime_two (by decide : 2∣12) j
  have hf' : CyclePilotFourier.eigenvalue j + CyclePilotFourier.eigenvalue (j+6)=0 := by
    simpa [Fin.sum_univ_two] using hf
  have hl : CyclePilotCorrelation.lam j + CyclePilotCorrelation.lam (j+6)=0 := by
    simpa [CyclePilotCorrelation.lam, Complex.add_re] using congrArg Complex.re hf'
  have hj' : CyclePilotCorrelation.lam j=0 := by
    simpa [CyclePilotCorrelation.lam] using congrArg Complex.re hj
  have he : CyclePilotCorrelation.lam (j+6)=CyclePilotCorrelation.lam j := by linarith
  rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp he with h|h
  · exfalso
    exact (by decide : ∀ x : ZMod 12, x+6≠x) j h
  · exact hz12_check j h

set_option maxHeartbeats 3000000 in
theorem row12 : ∀ h : ZMod 12,h≠0→ row tag12 phase12 weight12 27 h=0 := by decide

theorem finiteUniform12 :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T,0<t) ∧
      (∀ t ∈ T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod 12,(T.map (fun t => w t * Complex.normSq
        (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum=1/12 := by
  apply finiteUniform_integer_certificate (N := 12) (d := 2) (J := Fin 6)
    (by decide) tag12 phase12 weight12 27 hs12
  · intro p hp hd j
    have he : p∣2^2*3^1 := hd
    rcases hp.dvd_mul.mp he with ha|hb
    · have hpa := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).1 (hp.dvd_of_dvd_pow ha)
      subst p
      exact hf12_two j
    · have hpb := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).1 (hp.dvd_of_dvd_pow hb)
      subst p
      exact hf12_three j
  · exact hz12
  · decide
  · decide
  · decide
  · exact row12
#print axioms hs12
#print axioms hf12_two
#print axioms hf12_three
#print axioms hz12
#print axioms row12
#print axioms finiteUniform12
end CyclePilotSixthCertificate
