import CyclePilotPhaseSynthesis
import CyclePilotGeneralReadout

/-! Generic finite phase-law to physical common positive-time sampling
whenever actual observables have the specified finite cosine expansions. -/
noncomputable section
namespace CyclePilotPhaseReadout
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotCharacterWindow
  CyclePilotPhaseSynthesis CyclePilotMomentInterface CyclePilotGeneralReadout

variable {I J G : Type*} {K : Type} [Fintype I] [Fintype J] [AddCommGroup G] [Fintype K]

/-- Strict-slack phase law and linear target constraints imply an actual
common finite time law for any finite family of real cosine observables. -/
theorem finite_phase_law (a : I → ℝ) (g : I → G) (hs : sound a g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqm : ∑ j, q j = 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Ω : Finset ℝ) (w : ℝ → I → ℤ)
    (hpos : ∀ v ∈ Ω, 0 < v) (hw : ∀ v ∈ Ω, freq a (w v) = v)
    (Q : K → Poly) (obs : K → ℝ → ℝ) (desired : K → ℝ)
    (hobs : ∀ k t, obs k t = eval (Q k) t)
    (hcover : ∀ k, ∀ p ∈ Q k, p.2 ≠ 0 → |p.2| ∈ Ω)
    (htarget : ∀ k, ((Q k).map (fun p => p.1 *
      (if p.2 = 0 then 1 else target g χ q ε w |p.2|))).sum = desired k) :
    SamplingLaw obs desired := by
  have hh : obs = fun k => eval (Q k) := by funext k t; exact hobs k t
  rw [hh]
  obtain ⟨P, hct, hp, hm⟩ :=
    positive_phase_density a g hs χ q hq hqm ε hε hε1 Ω w hpos hw
  refine finitePoly P Q desired (by rw [hct]; norm_num) (fun t _ => hp t) ?_
  intro k
  rw [ct_product_moments, hct, one_mul, ← htarget k]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hk
  by_cases hz : p.2 = 0
  · simp [hz, moment_zero, hct]
  · simp only [hz, ite_false]
    rw [← moment_abs, hm _ (hcover k p hk hz)]

#print axioms finite_phase_law
end CyclePilotPhaseReadout
