import CyclePilotOrbitDensity
import CyclePilotApproxCriterion

noncomputable section
namespace CyclePilotOrbitClosure
open Finset Set Complex CyclePilotComplexReadout CyclePilotOrbitDensity
  CyclePilotWindowConnect CyclePilotWindowMass CyclePilotPhaseCriterion
  CyclePilotApproxCriterion
open scoped ComplexConjugate
variable {I : Type} [Fintype I]

def phaseError (a : I→ℝ) (z : Phase (n:=I)) (t : ℝ) : ℝ :=
  ∑ i,Complex.normSq (osc (a i) t-(z i:ℂ))

theorem phaseError_formula (a : I→ℝ) (z : Phase (n:=I)) (t : ℝ) :
    phaseError a z t = ∑ i,2*(1-(conj (z i:ℂ)*osc (a i) t).re) := by
  apply sum_congr rfl
  intro i _
  rw [Complex.normSq_sub,show osc (a i) t=((Circle.exp (a i*t)):ℂ) from rfl,
    Circle.normSq_coe,Circle.normSq_coe,mul_comm]
  ring

private theorem sum_sub (T : List ℝ) (f g : ℝ→ℝ) :
    (T.map (fun t=>f t-g t)).sum=(T.map f).sum-(T.map g).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem sum_read (T : List ℝ) (f : I→ℝ→ℝ) :
    (T.map (fun t=>∑ i,f i t)).sum=∑ i,(T.map (f i)).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

/-- Full oriented phase-vector approximation, at arbitrarily late times.
The quantitative bound is on the auxiliary counting box, not waiting time. -/
theorem approximate_phase_tail (a : I→ℝ) (z : Phase (n:=I)) (hz : legal a z)
    (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃ t, B<t ∧ phaseError a z t<δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*(Fintype.card I:ℝ))/δ)
  have hn0 : 0<n := by exact_mod_cast lt_of_le_of_lt (div_nonneg (by positivity) hδ.le) hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
  obtain ⟨T,q,hT,ht,hq,hm,hobs⟩ := oriented_moments a z hz n hn0 B hB
  have hbound (i : I) : 1-overlap n (generators a) (a i)≤1/(n:ℝ) := by
    simpa using (box_overlap n (generators a) [a i] hn0
      (by intro v hv; simp at hv; subst v; exact Or.inl (generator_mem a i))).2
  have hE : (T.map (fun t=>q t*phaseError a z t)).sum =
      ∑ i,2*(1-overlap n (generators a) (a i)) := by
    simp_rw [phaseError_formula,mul_sum]
    rw [sum_read]
    apply sum_congr rfl
    intro i _
    simp_rw [show ∀ t,q t*(2*(1-(conj (z i:ℂ)*osc (a i) t).re)) =
      2*(q t-q t*(conj (z i:ℂ)*osc (a i) t).re) by intro; ring]
    rw [List.sum_map_mul_left,sum_sub,hm,hobs]
  have hsmall : (T.map (fun t=>q t*phaseError a z t)).sum < δ := by
    rw [hE]
    calc
      _ ≤ ∑ _ : I, 2*(1/(n:ℝ)) := sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hbound i) (by norm_num))
      _ = (2*(Fintype.card I:ℝ))/n := by simp [div_eq_mul_inv]; ring
      _ < δ := (div_lt_iff₀ hnR).mpr (by have h := (div_lt_iff₀ hδ).mp hn; linarith)
  by_contra! hno
  have hle : (T.map (fun t=>q t*δ)).sum ≤ (T.map (fun t=>q t*phaseError a z t)).sum :=
    List.sum_le_sum (fun t htT=>mul_le_mul_of_nonneg_left (hno t (ht t htT)) (hq t htT))
  rw [List.sum_map_mul_right,hm,one_mul] at hle
  linarith

/-- All legitimate unit-phase vectors are in the closure of the genuine
positive orbit; conversely all genuine times satisfy all word relations. -/
theorem legal_phase_closure (a : I→ℝ) (B : ℝ) (hB : 0≤B) :
    closure ((timePhase a) '' Ioi B) = relationSpace a := by
  classical
  apply le_antisymm
  · apply closure_minimal
    · rintro _ ⟨t,ht,rfl⟩
      exact timePhase_legal a t
    · exact relationSpace_closed a
  · intro z hz
    apply Metric.mem_closure_iff.mpr
    intro δ hd
    obtain ⟨t,ht,he⟩ := approximate_phase_tail a z hz B (δ^2) hB (by positivity)
    refine ⟨timePhase a t,⟨t,ht,rfl⟩,?_⟩
    rw [dist_pi_lt_iff hd]
    intro i
    have hi : Complex.normSq (osc (a i) t-(z i:ℂ)) ≤ phaseError a z t :=
      single_le_sum (fun j _=>Complex.normSq_nonneg _) (mem_univ i)
    have hh := lt_of_le_of_lt hi he
    rw [Complex.normSq_eq_norm_sq] at hh
    have hn : ‖osc (a i) t-(z i:ℂ)‖ < δ := by
      nlinarith [norm_nonneg (osc (a i) t-(z i:ℂ))]
    rw [dist_comm]
    change dist (osc (a i) t) (z i:ℂ)<δ
    rwa [dist_eq_norm]

#print axioms approximate_phase_tail
#print axioms legal_phase_closure
end CyclePilotOrbitClosure

