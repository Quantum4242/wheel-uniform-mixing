import CyclePilotRealHamiltonian

/-! Exact finite phase algebra and relation constraints for physical
Hamiltonian evolution. No orbit-density claim is used. -/
noncomputable section
namespace CyclePilotPhaseCriterion
open Finset CyclePilotRealHamiltonian CyclePilotGeneralReadout

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Phase := n → Circle

def timePhase (lam : n → ℝ) (t : ℝ) : Phase (n := n) :=
  fun r => Circle.exp (lam r*t)

def legal (lam : n → ℝ) (z : Phase (n := n)) : Prop :=
  ∀ w : n → ℤ, (∑ r, (w r : ℝ)*lam r) = 0 → ∏ r, z r ^ w r = 1

private theorem circle_exp_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    Circle.exp (∑ r ∈ S, f r) = ∏ r ∈ S, Circle.exp (f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Circle.exp_zero]
  | insert a S ha ih => simp [ha, Circle.exp_add, ih]

omit [DecidableEq n] in
theorem timePhase_legal (lam : n → ℝ) (t : ℝ) : legal lam (timePhase lam t) := by
  intro w h
  simp only [timePhase, ← Circle.exp_intCast_mul, ← circle_exp_sum]
  have he (r : n) : (w r : ℝ)*(lam r*t) = ((w r : ℝ)*lam r)*t := by ring
  simp_rw [he, ← sum_mul, h, zero_mul, Circle.exp_zero]

def phaseMix (U : (Matrix n n ℝ)ˣ) (z : Phase (n := n)) (ij : n×n) : ℝ :=
  Complex.normSq (∑ r, (weight U ij r : ℂ)*(z r : ℂ))

/-- Actual norm-squared matrix exponential equals its finite phase
observable at the actual continuous-time phase vector. -/
theorem phaseMix_time (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n → ℝ)
    (hH : H = (U : Matrix n n ℝ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix n n ℝ))
    (t : ℝ) (ij : n × n) :
    phaseMix U (timePhase lam t) ij = mixing H ij t := by
  rw [physical_cosine H U lam hH, eval_mixingTerms]
  simp only [phaseMix,timePhase,Circle.coe_exp]
  exact normSq_cosSum (weight U ij) lam t

def phasePair (z : Phase (n := n)) (r s : n) : ℝ :=
  (z r : ℂ).re * (z s : ℂ).re + (z r : ℂ).im * (z s : ℂ).im

theorem phaseMix_pair (U : (Matrix n n ℝ)ˣ) (z : Phase (n := n)) (ij : n×n) :
    phaseMix U z ij = ∑ r, ∑ s, weight U ij r * weight U ij s * phasePair z r s := by
  rw [phaseMix, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  unfold phasePair
  ring

def InstantAt (H : Matrix n n ℝ) (desired : n×n→ℝ) (t : ℝ) : Prop :=
  ∀ ij, mixing H ij t = desired ij

def ExactPhase (U : (Matrix n n ℝ)ˣ) (desired : n×n→ℝ) (z : Phase (n := n)) : Prop :=
  ∀ ij, phaseMix U z ij = desired ij

theorem instant_iff_actual_phase (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (t : ℝ) :
    InstantAt H desired t ↔ ExactPhase U desired (timePhase lam t) := by
  simp only [InstantAt, ExactPhase, phaseMix_time H U lam hH]

theorem instantaneous_legal_necessary (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (h : ∃ t, 0<t ∧ InstantAt H desired t) :
    ∃ z, legal lam z ∧ ExactPhase U desired z := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨timePhase lam t, timePhase_legal lam t, (instant_iff_actual_phase H U lam hH desired t).mp h⟩

abbrev PhaseAtom := Phase (n := n) × ℝ

def ValidAtoms (lam : n→ℝ) (L : List (PhaseAtom (n := n))) : Prop :=
  L ≠ [] ∧ (∀ p ∈ L, 0 ≤ p.2 ∧ legal lam p.1) ∧ (L.map Prod.snd).sum = 1

def phaseMoment (L : List (PhaseAtom (n := n))) (r s : n) : ℝ :=
  (L.map (fun p => p.2 * phasePair p.1 r s)).sum

private theorem sum_list_fin {α β : Type*} [Fintype β] (L : List α) (f : α → β → ℝ) :
    (L.map (fun x => ∑ k, f x k)).sum = ∑ k, (L.map (fun x => f x k)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih, sum_add_distrib]

theorem weighted_phase_linear (U : (Matrix n n ℝ)ˣ) (L : List (PhaseAtom (n := n))) (ij : n×n) :
    (L.map (fun p => p.2 * phaseMix U p.1 ij)).sum =
      ∑ r, ∑ s, weight U ij r * weight U ij s * phaseMoment L r s := by
  simp_rw [phaseMix_pair, mul_sum, sum_list_fin]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  simp_rw [show ∀ p : PhaseAtom (n := n), p.2 * (weight U ij r * weight U ij s * phasePair p.1 r s) =
    (weight U ij r * weight U ij s) * (p.2*phasePair p.1 r s) by intro p; ring]
  rw [List.sum_map_mul_left]
  rfl

/-- Exact equivalence on phase space: finite weighted phase observables
are the linear equations in their real pair moments. This does not say
every arbitrary phase atom is reached at an actual time. -/
theorem finite_phase_convex_iff (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ) (desired : n×n→ℝ) :
    (∃ L, ValidAtoms lam L ∧ ∀ ij, (L.map (fun p => p.2 * phaseMix U p.1 ij)).sum = desired ij) ↔
    (∃ L, ValidAtoms lam L ∧ ∀ ij,
      (∑ r, ∑ s, weight U ij r * weight U ij s * phaseMoment L r s) = desired ij) := by
  simp_rw [weighted_phase_linear]

/-- Actual finite time probability laws always yield finite phase atoms
satisfying all exact integer relation equations. Atom-pairs preserve
weights even when different times have the same phase vector. -/
theorem time_law_phase_necessary (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (h : SamplingLaw (mixing H) desired) :
    ∃ L, ValidAtoms lam L ∧ ∀ ij,
      (∑ r, ∑ s, weight U ij r * weight U ij s * phaseMoment L r s) = desired ij := by
  rw [← finite_phase_convex_iff]
  obtain ⟨T,w,hT,ht,hw,hm,havg⟩ := h
  refine ⟨T.map (fun t => (timePhase lam t,w t)), ?_, ?_⟩
  · refine ⟨by simp [hT], ?_, ?_⟩
    · intro p hp
      obtain ⟨t,ht,he⟩ := List.mem_map.mp hp
      subst p
      exact ⟨hw t ht,timePhase_legal lam t⟩
    · simpa [List.map_map, Function.comp_def] using hm
  · intro ij
    simpa [List.map_map, Function.comp_def, phaseMix_time H U lam hH] using havg ij

#print axioms timePhase_legal
#print axioms phaseMix_time
#print axioms instant_iff_actual_phase
#print axioms weighted_phase_linear
#print axioms finite_phase_convex_iff
#print axioms time_law_phase_necessary
end CyclePilotPhaseCriterion
