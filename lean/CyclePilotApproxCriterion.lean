import CyclePilotPhaseCriterion

/-! Compact phase torus: approximate physical mixing necessarily has an
exact phase solution. The converse explicitly assumes positive-orbit
density and is not an unconditional Kronecker theorem. -/
noncomputable section
namespace CyclePilotApproxCriterion
open Finset CyclePilotRealHamiltonian CyclePilotPhaseCriterion

variable {n : Type} [Fintype n] [DecidableEq n]

def relationSpace (lam : n→ℝ) : Set (Phase (n := n)) := {z | legal lam z}

omit [DecidableEq n] in
theorem relationSpace_closed (lam : n→ℝ) : IsClosed (relationSpace lam) := by
  have he : relationSpace lam =
      ⋂ (w : {w : n→ℤ // (∑ r, (w r : ℝ)*lam r)=0}), {z : Phase (n := n) | ∏ r, z r ^ w.val r = 1} := by
    ext z
    simp [relationSpace, legal]
  rw [he]
  apply isClosed_iInter
  intro w
  apply isClosed_eq
  · exact continuous_finsetProd _ (fun r _ => (continuous_apply r).zpow _)
  · exact continuous_const

theorem phaseMix_continuous (U : (Matrix n n ℝ)ˣ) (ij : n×n) :
    Continuous (fun z : Phase (n := n) => phaseMix U z ij) := by
  unfold phaseMix
  apply Complex.continuous_normSq.comp
  exact continuous_finsetSum _ (fun r _ => continuous_const.mul (continuous_subtype_val.comp (continuous_apply r)))

theorem phaseImage_continuous (U : (Matrix n n ℝ)ˣ) :
    Continuous (fun z : Phase (n := n) => phaseMix U z) :=
  continuous_pi fun ij => phaseMix_continuous U ij

def ApproxTime (H : Matrix n n ℝ) (desired : n×n→ℝ) : Prop :=
  ∀ δ>0, ∃ t, 0<t ∧ ∀ ij, |mixing H ij t - desired ij| < δ

def PositiveOrbit (lam : n→ℝ) : Set (Phase (n := n)) :=
  {z | ∃ t, 0<t ∧ z=timePhase lam t}

omit [DecidableEq n] in
theorem orbit_legal (lam : n→ℝ) : PositiveOrbit lam ⊆ relationSpace lam := by
  rintro z ⟨t,ht,rfl⟩
  exact timePhase_legal lam t

/-- Compactness provides an exact admissible phase vector from arbitrary
actual-time approximation. No identification of the whole torus with
the orbit closure is used. -/
theorem approx_phase_necessary (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (h : ApproxTime H desired) :
    ∃ z, legal lam z ∧ ExactPhase U desired z := by
  have hc : IsCompact (relationSpace lam) := (relationSpace_closed lam).isCompact
  have hclosed := (hc.image (phaseImage_continuous U)).isClosed
  have hmem : desired ∈ closure ((fun z : Phase (n := n) => phaseMix U z) '' relationSpace lam) := by
    apply Metric.mem_closure_iff.mpr
    intro δ hd
    obtain ⟨t,ht,hap⟩ := h δ hd
    refine ⟨phaseMix U (timePhase lam t), ⟨timePhase lam t,timePhase_legal lam t,rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hd]
    intro ij
    simpa [Real.dist_eq, phaseMix_time H U lam hH, abs_sub_comm] using hap ij
  rw [hclosed.closure_eq] at hmem
  obtain ⟨z,hz,he⟩ := hmem
  exact ⟨z,hz,fun ij => congrFun he ij⟩

/-- Under an explicit density hypothesis, exact legal phase solutions are
equivalent to arbitrary physical approximation. The density hypothesis
is not proved here. -/
theorem approx_iff_phase_of_dense (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (hD : relationSpace lam ⊆ closure (PositiveOrbit lam)) :
    ApproxTime H desired ↔ ∃ z, legal lam z ∧ ExactPhase U desired z := by
  constructor
  · exact approx_phase_necessary H U lam hH desired
  · rintro ⟨z,hz,hphase⟩ δ hd
    have hC := (phaseImage_continuous U).continuousAt (x := z)
    obtain ⟨ε,hε,hcont⟩ := Metric.continuousAt_iff.mp hC δ hd
    obtain ⟨z',hz',hdist⟩ := Metric.mem_closure_iff.mp (hD hz) ε hε
    obtain ⟨t,ht,rfl⟩ := hz'
    have hh := hcont (by simpa [dist_comm] using hdist)
    have heq : phaseMix U z = desired := funext hphase
    rw [heq] at hh
    refine ⟨t,ht,?_⟩
    intro ij
    have h := (dist_pi_lt_iff hd).mp hh ij
    simpa [Real.dist_eq, phaseMix_time H U lam hH] using h

#print axioms relationSpace_closed
#print axioms phaseImage_continuous
#print axioms approx_phase_necessary
#print axioms approx_iff_phase_of_dense
end CyclePilotApproxCriterion
