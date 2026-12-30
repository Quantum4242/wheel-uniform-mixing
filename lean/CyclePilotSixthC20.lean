import CyclePilotSixthCertificate
import CyclePilotSquarefreeAxis

/-! C20 exact certificate, transcribed from the private integer phase archive. -/
namespace CyclePilotSixthCertificate
open Finset
def tag20 : ZMod 20 → Fin 4 → ZMod 6 := fun x =>
  (![![2,0,0,0],
  ![0,2,5,0],
  ![1,0,0,1],
  ![0,0,1,0],
  ![0,0,0,1],
  ![0,0,0,0],
  ![0,0,0,5],
  ![0,0,5,0],
  ![5,0,0,5],
  ![0,4,1,0],
  ![4,0,0,0],
  ![0,4,1,0],
  ![5,0,0,5],
  ![0,0,5,0],
  ![0,0,0,5],
  ![0,0,0,0],
  ![0,0,0,1],
  ![0,0,1,0],
  ![1,0,0,1],
  ![0,2,5,0]] : Fin 20 → Fin 4 → ZMod 6) ⟨x.val,ZMod.val_lt x⟩
def phase20 : Fin 11 → Fin 4 → ZMod 6 := ![![1,1,1,1],
  ![4,1,2,0],
  ![1,0,1,1],
  ![0,1,0,1],
  ![1,0,2,0],
  ![1,1,3,0],
  ![3,2,1,1],
  ![5,1,3,0],
  ![4,0,2,1],
  ![1,0,2,1],
  ![0,2,1,1]]
def weight20 : Fin 11 → ℤ := ![5315884,37090718,4697376,3491754,10217968,12017038,3629134,18569092,18902541,21754759,4724644]

theorem hs20 : ∀ j,tag20 (-j)=tag20 j := by decide
theorem hf20_two : ∀ j : ZMod 20, ∑ l : Fin 2,tag20 (j+(l:ℕ) • (10:ZMod 20))=0 := by decide
theorem hf20_five : ∀ j : ZMod 20, ∑ l : Fin 5,tag20 (j+(l:ℕ) • (4:ZMod 20))=0 := by decide
theorem hz20_check : ∀ j : ZMod 20, j+10= -j → tag20 j=0 := by decide
theorem hz20 (j : ZMod 20) (hj : CyclePilotFourier.eigenvalue j=0) : tag20 j=0 := by
  have hf := CyclePilotProjection.eigenvalue_fibre_sum 2 Nat.prime_two (by decide : 2∣20) j
  have hf' : CyclePilotFourier.eigenvalue j + CyclePilotFourier.eigenvalue (j+10)=0 := by
    simpa [Fin.sum_univ_two] using hf
  have hl : CyclePilotCorrelation.lam j + CyclePilotCorrelation.lam (j+10)=0 := by
    simpa [CyclePilotCorrelation.lam, Complex.add_re] using congrArg Complex.re hf'
  have hj' : CyclePilotCorrelation.lam j=0 := by
    simpa [CyclePilotCorrelation.lam] using congrArg Complex.re hj
  have he : CyclePilotCorrelation.lam (j+10)=CyclePilotCorrelation.lam j := by linarith
  rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp he with h|h
  · exfalso
    exact (by decide : ∀ x : ZMod 20, x+10≠x) j h
  · exact hz20_check j h

set_option maxHeartbeats 3000000 in
theorem row20 : ∀ h : ZMod 20,h≠0→ row tag20 phase20 weight20 1418292 h=0 := by decide

theorem finiteUniform20 :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T,0<t) ∧
      (∀ t ∈ T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod 20,(T.map (fun t => w t * Complex.normSq
        (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum=1/20 := by
  apply finiteUniform_integer_certificate (N := 20) (d := 4) (J := Fin 11)
    (by decide) tag20 phase20 weight20 1418292 hs20
  · intro p hp hd j
    have he : p∣2^2*5^1 := hd
    rcases hp.dvd_mul.mp he with ha|hb
    · have hpa := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).1 (hp.dvd_of_dvd_pow ha)
      subst p
      exact hf20_two j
    · have hpb := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).1 (hp.dvd_of_dvd_pow hb)
      subst p
      exact hf20_five j
  · exact hz20
  · decide
  · decide
  · decide
  · exact row20
#print axioms hs20
#print axioms hf20_two
#print axioms hf20_five
#print axioms hz20
#print axioms row20
#print axioms finiteUniform20
end CyclePilotSixthCertificate
