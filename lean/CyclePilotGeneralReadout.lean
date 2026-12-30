import CyclePilotMomentInterface

/-! Generic finite-family readout, independent of any graph.
A real symmetric finite Hamiltonian has cosine-polynomial probability
observables; the spectral expansion is an explicit premise here.
Repeated raw terms and zero frequencies are handled by the CT algebra. -/
noncomputable section
namespace CyclePilotGeneralReadout
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotMomentInterface

def SamplingLaw {ι : Type} (obs : ι → ℝ → ℝ) (target : ι → ℝ) : Prop :=
  ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
    (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
    ∀ j, (T.map (fun t => w t * obs j t)).sum = target j

/-- A single positive-time law reads out any finite family exactly.
No independent frequency-set or actual-time assumption is needed. -/
theorem finitePoly {ι : Type} [Fintype ι] (P : Poly) (Q : ι → Poly)
    (target : ι → ℝ) (hc : 0 < ct P)
    (hd : ∀ t, 0 < t → 0 ≤ eval P t)
    (hz : ∀ j, ct (product P (Q j)) = ct P * target j) :
    SamplingLaw (fun j => eval (Q j)) target := by
  classical
  let qs := fun j => positiveTerms (product P (Q j))
  let S := ((positiveTerms P).map Prod.snd ++
    Finset.univ.toList.flatMap (fun j => (qs j).map Prod.snd)).dedup
  unfold SamplingLaw
  apply CyclePilotReal.finiteReadout (ι := ι) S (eval P) (fun j => eval (Q j))
    (ct P) target (positiveTerms P) qs hc hd
  · exact eval_normalize P
  · intro j t
    rw [← eval_product, eval_normalize, hz j]
  · intro p hp
    apply List.mem_dedup.mpr
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro j p hp
    apply List.mem_dedup.mpr
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

/-- Uniform base margin pays the finite moment correction; linear targets
then imply exact simultaneous sampling for arbitrary observables given
their cosine expansions (e.g. entries of real-Hamiltonian mixing). -/
theorem finiteCorrected {ι : Type} [Fintype ι] (P : Poly)
    (Q : ι → Poly) (obs : ι → ℝ → ℝ) (target : ι → ℝ)
    (hobs : ∀ j t, obs j t = eval (Q j) t)
    (Ω : Finset ℝ) (m : ℝ → ℝ) (ε : ℝ)
    (hc : 0 < ct P) (hp : ∀ v ∈ Ω, 0 < v)
    (hbase : ∀ t, ε ≤ eval P t)
    (hmarg : 2 * ∑ v ∈ Ω, |m v - moment P v| ≤ ε)
    (hcover : ∀ j, ∀ q ∈ Q j, q.2 ≠ 0 → |q.2| ∈ Ω)
    (htarget : ∀ j, ((Q j).map (fun q =>
      q.1 * (if q.2 = 0 then ct P else m |q.2|))).sum = ct P * target j) :
    SamplingLaw obs target := by
  have hobs' : obs = fun j => eval (Q j) := by
    funext j t
    exact hobs j t
  rw [hobs']
  obtain ⟨F, hF, hnonneg, hm⟩ := corrected_density P Ω m ε hp hbase hmarg
  refine finitePoly F Q target (hF.symm ▸ hc) (fun t _ => hnonneg t) ?_
  intro j
  rw [ct_product_moments, hF, ← htarget j]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  by_cases hz : q.2 = 0
  · simp [hz, moment_zero, hF]
  · simp only [hz, ite_false]
    rw [← moment_abs, hm _ (hcover j q hq hz)]

#print axioms finitePoly
#print axioms finiteCorrected
end CyclePilotGeneralReadout
