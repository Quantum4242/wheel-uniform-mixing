import CyclePilotExceptionAverage
import CyclePilotExceptionLayoutConcrete

/-! The positive law on an actual enlarged odd order. The new axis
may be of any odd prime size, and the selected future third-root
powers are exactly zero on the compensated central column. -/
noncomputable section
namespace CyclePilotExceptionPositiveLaw
open scoped BigOperators ComplexConjugate
open Finset CyclePilotPrimeIntroCRT CyclePilotExceptionLayout CyclePilotExceptionGrid
open CyclePilotExceptionTwirl CyclePilotExceptionPhysicalPairs CyclePilotExceptionAverage
open CyclePilotExceptionOverlap CyclePilotCoreFiniteRetarget CyclePilotCoreRowLaw
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (2*m)] [NeZero (m*p)]
variable {R K J : Type} [Fintype R] [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]
variable [Fact p.Prime]

omit [NeZero m] [NeZero p] [NeZero (2*m)] [NeZero (m*p)] in
theorem distinguished_central (hc : m.Coprime p) (h3 : 3∣m) :
    (crt hc (((m*p/3:ℕ):ZMod (m*p)))).2=0 := by
  have hd : m*p/3=(m/3)*p := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0<3)
    rw [Nat.div_mul_cancel (dvd_mul_of_dvd_left h3 p)]
    calc
      m*p=(m/3*3)*p := by rw [Nat.div_mul_cancel h3]
      _ = (m/3)*p*3 := by ring
  rw [hd,map_natCast,Nat.cast_mul]
  change ((m/3:ℕ):ZMod p)*(p:ZMod p)=0
  simp

theorem positive_law {δ : ℝ} {P0 : Finset ℤ} (B : FiniteMarginLaw m J δ P0)
    (hm : 1<m) (hom : Odd m) (hop : Odd p) (hc : m.Coprime p)
    (L : Layout p R K)
    (hpow : (3∣m ∧ (∃ k : K,∀ l : K,l=k)) →
      ∑ a,(B.weight a:ℂ)*((B.phase a ((m/3:ℕ):ZMod m))^(Fintype.card R:ℤ):Circle)=0)
    (P : Finset ℤ) (hP : ∀ k∈P,k≠0) (h3 : 3∣m ∨ P=∅) :
    ∃ n : ℕ, Nonempty (RowLaw (m*p) ((J×(K→Fin n×Fin 2))×Nonzero (p:=p))
      (rowValue (Fintype.card R) δ hc) P) := by
  classical
  have hp : p.Prime := Fact.out
  let x0 : ZMod (m*p) := if 3∣m then ((m*p/3:ℕ):ZMod (m*p)) else 0
  have hx0 : (crt hc x0).2=0 := by
    by_cases h : 3∣m
    · simpa [x0,h] using distinguished_central hc h
    · simp [x0,h]
  have hN : 1<m*p := by have := Nat.le_mul_of_pos_right m hp.pos; omega
  obtain ⟨n,Z,Q,hq,hqm,hz,hr,hD,hS,hpow'⟩ := legal_filtered_pairs hm hom hp (hom.mul hop) hc L
    B.phase B.weight B.nonneg B.mass B.legal B.reflect hpow P hP x0 hx0
  refine ⟨n,⟨⟨twirlWeight Q,twirlPhase hc Z,?_,twirl_mass Q hqm,?_,?_,?_,?_,?_⟩⟩⟩
  · intro a
    exact div_nonneg (hq a.1) (by positivity)
  · intro a
    exact unit_legal hN (hom.mul hop) (Z a.1) (hz a.1) (hr a.1) (liftUnit hc a.2)
  · intro a x
    simp [twirlPhase,mul_neg,hr]
  · intro h hh
    rw [← reg_card L]
    exact twirl_actual_diff B hom hop hc (regSet L) (reg_reflect L) (center_not_reg L) Z Q hD h hh
  · intro h
    exact twirl_actual_sum B hc (regSet L) Z Q hS h
  · intro k hk
    have h : 3∣m := h3.resolve_right (by rintro rfl; simp at hk)
    simpa only [x0,ite_eq_left h] using twirl_power hc Z Q x0 hx0 k (hpow' k hk)

#print axioms distinguished_central
#print axioms positive_law
end CyclePilotExceptionPositiveLaw
