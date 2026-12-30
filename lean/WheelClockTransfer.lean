import CyclePilotOrbitClosure
import CenteredFaceCore
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set Filter CyclePilotPhaseCriterion CyclePilotOrbitClosure
open scoped Topology
namespace WheelClockTransfer

variable {I : Type} [Fintype I]

/-- Unlike arbitrary phase equations, fixing one nonzero oscillator admits
an exact time correction. The legal phases with that coordinate fixed are
dense in genuine clock samples, even on every positive-time tail. -/
theorem clock_closure (a : I → ℝ) (j : I) (hj : a j ≠ 0)
    (c : Circle) (B : ℝ) (hB : 0 ≤ B) :
    closure (timePhase a '' {t | B < t ∧ timePhase a t j = c}) =
      {z : I → Circle | legal a z ∧ z j = c} := by
  classical
  apply le_antisymm
  · apply closure_minimal
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨timePhase_legal a t, ht.2⟩
    · exact (CyclePilotApproxCriterion.relationSpace_closed a).inter
        (isClosed_eq (continuous_apply j) continuous_const)
  · intro z hz
    have hmem : z ∈ closure (timePhase a '' Ioi (B+1)) := by
      rw [legal_phase_closure a (B+1) (by linarith)]
      exact hz.1
    obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hmem
    choose t ht he using hu
    have hl : Tendsto (fun k => timePhase a (t k)) atTop (𝓝 z) := by
      simpa only [he] using hlim
    have hjlim : Tendsto (fun k => timePhase a (t k) j) atTop (𝓝 c) := by
      rw [← hz.2]
      exact (continuous_apply j).continuousAt.tendsto.comp hl
    let d : ℕ → Circle := fun k => c / timePhase a (t k) j
    have hd : Tendsto d atTop (𝓝 1) := by
      simpa [d,div_eq_mul_inv] using (tendsto_const_nhds (x:=c)).mul hjlim.inv
    let e : ℕ → ℝ := fun k => Complex.arg (d k : ℂ) / a j
    have he0 : Tendsto e atTop (𝓝 0) := by
      have harg : ContinuousAt (fun z : Circle => Complex.arg (z : ℂ)) 1 := by
        exact Complex.continuousAt_arg (by simp [Complex.slitPlane]) |>.comp continuous_subtype_val.continuousAt
      simpa [e] using (harg.tendsto.comp hd).div_const (a j)
    have hc (k : ℕ) : timePhase a (t k + e k) j = c := by
      unfold timePhase
      rw [mul_add, Circle.exp_add, show a j * e k = Complex.arg (d k : ℂ) by dsimp [e]; field_simp,
        Circle.exp_arg]
      change timePhase a (t k) j * (c / timePhase a (t k) j) = c
      simp [div_eq_mul_inv, mul_left_comm]
    have hphase : Tendsto (fun k => timePhase a (t k + e k)) atTop (𝓝 z) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hi := (tendsto_pi_nhds.mp hl) i
      have he' : Tendsto (fun k => Circle.exp (a i * e k)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using Circle.exp.continuous.continuousAt.tendsto.comp
          (tendsto_const_nhds (x:=a i) |>.mul he0)
      simpa only [timePhase, mul_add, Circle.exp_add, mul_one] using hi.mul he'
    have hpos : ∀ᶠ k in atTop, B < t k + e k := by
      filter_upwards [he0.eventually (lt_mem_nhds (show (-1:ℝ)<0 by norm_num))] with k hk
      have hh := ht k
      change B+1<t k at hh
      linarith
    apply isClosed_closure.mem_of_tendsto hphase
    filter_upwards [hpos] with k hk
    exact subset_closure ⟨t k+e k,⟨hk,hc k⟩,rfl⟩


/-- The correction theorem also works for any closed collection of clock
phases, in particular both antipodal phases of a forced hub clock. -/
theorem clock_readout_closure {E : Type*} [TopologicalSpace E]
    (a : I → ℝ) (j : I) (hj : a j ≠ 0)
    (C : Set Circle) (hC : IsClosed C) (B : ℝ) (hB : 0 ≤ B)
    (F : (I → Circle) → E) (hF : Continuous F) :
    closure ((F ∘ timePhase a) '' {t | B < t ∧ timePhase a t j ∈ C}) =
      closure (F '' {z | legal a z ∧ z j ∈ C}) := by
  have he : closure (timePhase a '' {t | B<t ∧ timePhase a t j ∈ C}) =
      {z : I → Circle | legal a z ∧ z j ∈ C} := by
    apply le_antisymm
    · apply closure_minimal
      · rintro _ ⟨t,ht,rfl⟩
        exact ⟨timePhase_legal a t,ht.2⟩
      · exact (CyclePilotApproxCriterion.relationSpace_closed a).inter
          (hC.preimage (continuous_apply j))
    · intro z hz
      have hm : z ∈ closure (timePhase a '' {t | B<t ∧ timePhase a t j=z j}) := by
        rw [clock_closure a j hj (z j) B hB]
        exact ⟨hz.1,rfl⟩
      apply closure_mono _ hm
      exact image_mono (fun t ht=>⟨ht.1,ht.2 ▸ hz.2⟩)
  rw [← he, closure_image_closure hF, image_image]
  rfl

/-- A strict convex certificate in the readout space (which may itself
be a relative linear span) gives a genuine finite law on late exact clock
times, bounded by the dimension of the readout plus one. -/
theorem clock_law {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : I → ℝ) (j : I) (hj : a j ≠ 0)
    (C : Set Circle) (hC : IsClosed C) (B : ℝ) (hB : 0 ≤ B)
    (F : (I → Circle) → E) (hF : Continuous F)
    (h : (0:E) ∈ interior (closure (convexHull ℝ (F '' {z | legal a z ∧ z j ∈ C})))) :
    ∃ (K : Type) (_ : Fintype K) (t w : K → ℝ),
      Fintype.card K ≤ Module.finrank ℝ E + 1 ∧
      Function.Injective t ∧ (∀ k, B<t k ∧ timePhase a (t k) j ∈ C) ∧
      (∀ k,0<w k) ∧ (∑ k,w k=1) ∧ ∑ k,w k • F (timePhase a (t k))=0 := by
  classical
  let D : Set ℝ := {t | B<t ∧ timePhase a t j ∈ C}
  let S : Set E := (F ∘ timePhase a) '' D
  have he := CenteredFaceCore.closedHull_eq_of_closure_eq
    (clock_readout_closure a j hj C hC B hB F hF)
  have hm : (0:E) ∈ convexHull ℝ S :=
    CenteredFaceCore.interior_closedHull_subset_hull S (he.symm ▸ h)
  obtain ⟨K,hK,y,w,hy,hind,hw,hmass,hs⟩ := eq_pos_convex_span_of_mem_convexHull hm
  let _ : Fintype K := hK
  choose t ht hty using fun k=>hy ⟨k,rfl⟩
  refine ⟨K,hK,t,w, hind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1),?_,ht,hw,hmass,?_⟩
  · intro k l hkl
    apply hind.injective
    rw [← hty k,← hty l,hkl]
  · calc
      _ = ∑ k,w k • y k := Finset.sum_congr rfl (fun k _=>congrArg (w k • ·) (hty k))
      _ = 0 := hs

#print axioms clock_closure
#print axioms clock_readout_closure
#print axioms clock_law

end WheelClockTransfer

