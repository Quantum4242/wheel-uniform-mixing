import CyclePilotWordPhaseAlgebra

/-! A single legal phase yields actual finite expected word-observables,
with arbitrary positive Haar slack. -/
noncomputable section
namespace CyclePilotWordExpectation
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotCharacterWindow
  CyclePilotPhaseSynthesis CyclePilotPhaseReadout CyclePilotPhaseCriterion
  CyclePilotWordPhaseAlgebra CyclePilotGeneralReadout CyclePilotMomentInterface

variable {n : Type} [Fintype n]

def identityChar : AddChar (Additive Circle) Circle where
  toFun := Additive.toMul
  map_zero_eq_one' := rfl
  map_add_eq_mul' := fun _ _ => rfl

theorem tag_phase (z : Phase (n:=n)) (w : Word (n:=n)) :
    (tag (fun r => Additive.ofMul (z r)) w).toMul = wordPhase z w := by
  simp [tag, wordPhase]

theorem legal_sound (lam : n→ℝ) (z : Phase (n:=n)) (hz : legal lam z) :
    sound lam (fun r => Additive.ofMul (z r)) := by
  intro w hw
  apply Additive.toMul.injective
  rw [tag_phase]
  exact hz w hw

theorem phaseVal_eq_of_freq_eq (lam : n→ℝ) (z : Phase (n:=n)) (hz : legal lam z)
    (u v : Word (n:=n)) (h : freq lam u = freq lam v) : phaseVal z u = phaseVal z v := by
  have he := label_eq_of_freq_eq lam _ (legal_sound lam z hz) u v h
  have h' := congrArg Additive.toMul he
  simpa [tag_phase, phaseVal] using congrArg (fun x : Circle => (x : ℂ).re) h'

theorem phaseVal_neg (z : Phase (n:=n)) (w : Word (n:=n)) : phaseVal z (-w) = phaseVal z w := by
  rw [← zero_sub w]
  unfold phaseVal
  rw [wordPhase_sub]
  simp [wordPhase]

def frequencies (lam : n→ℝ) (P : WordPoly (n:=n)) : Finset ℝ :=
  ((P.map (fun p => |freq lam p.2|)).toFinset).filter (fun v => 0<v)

theorem freq_mem (lam : n→ℝ) (P : WordPoly (n:=n)) (p : ℝ × Word (n:=n))
    (hp : p∈P) (hn : freq lam p.2 ≠ 0) : |freq lam p.2| ∈ frequencies lam P :=
  mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩),abs_pos.mpr hn⟩

theorem frequency_word (lam : n→ℝ) (P : WordPoly (n:=n)) (v : ℝ)
    (hv : v ∈ frequencies lam P) : ∃ w : Word (n:=n), freq lam w=v := by
  obtain ⟨h,_⟩ := mem_filter.mp hv
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  by_cases h : 0≤freq lam p.2
  · exact ⟨p.2, (abs_of_nonneg h).symm.trans he⟩
  · refine ⟨-p.2, ?_⟩
    rw [← zero_sub, freq_sub]
    simp [freq] at ⊢
    exact (abs_of_neg (lt_of_not_ge h)).symm.trans he

def rep (lam : n→ℝ) (P : WordPoly (n:=n)) (v : ℝ) : Word (n:=n) :=
  if h : v∈frequencies lam P then Classical.choose (frequency_word lam P v h) else 0

theorem rep_frequency (lam : n→ℝ) (P : WordPoly (n:=n)) (v : ℝ) (hv : v∈frequencies lam P) :
    freq lam (rep lam P v)=v := by
  simp only [rep,dite_eq_left hv]
  exact Classical.choose_spec (frequency_word lam P v hv)

theorem word_expectation (lam : n→ℝ) (z : Phase (n:=n)) (hz : legal lam z)
    (P : WordPoly (n:=n)) (ε : ℝ) (he : 0<ε) (he1 : ε≤1) :
    SamplingLaw (fun _ : Unit => eval (raw lam P))
      (fun _ => (1-ε)*wordEval z P + ε*ct (raw lam P)) := by
  let Ω := frequencies lam P
  let w := rep lam P
  have hp (v : ℝ) (hv : v∈Ω) : 0<v := (mem_filter.mp hv).2
  obtain ⟨D,hD,hnD,hm⟩ := positive_phase_density lam (fun r => Additive.ofMul (z r))
    (legal_sound lam z hz) (fun _ : Unit => identityChar) (fun _ => 1)
    (by intro; norm_num) (by simp) ε he he1 Ω w hp (rep_frequency lam P)
  have hm' (v : ℝ) (hv : v∈Ω) : moment D v=(1-ε)*phaseVal z (w v) := by
    simpa [target,ch,identityChar,tag_phase,phaseVal] using hm v hv
  refine finitePoly D (fun _ : Unit => raw lam P) _ (by rw[hD];norm_num) (fun t _ => hnD t) ?_
  intro j
  rw [ct_product_moments,hD,one_mul]
  have hterm (p : ℝ×Word (n:=n)) (hpP : p∈P) :
      p.1*moment D (freq lam p.2) =
        (1-ε)*(p.1*phaseVal z p.2)+ε*(if freq lam p.2=0 then p.1 else 0) := by
    by_cases h : freq lam p.2=0
    · rw [h,moment_zero,hD,phaseVal_zero_freq lam z hz _ h]
      simp
      ring
    · have hv := freq_mem lam P p hpP h
      rw [← moment_abs, hm' _ hv]
      have hh : phaseVal z (w |freq lam p.2|) = phaseVal z p.2 := by
        by_cases hn : 0≤freq lam p.2
        · apply phaseVal_eq_of_freq_eq lam z hz
          rw [rep_frequency lam P _ hv, abs_of_nonneg hn]
        · rw [← phaseVal_neg z p.2]
          apply phaseVal_eq_of_freq_eq lam z hz
          rw [rep_frequency lam P _ hv, abs_of_neg (lt_of_not_ge hn), ← zero_sub p.2, freq_sub]
          simp [freq]
      rw [hh]
      simp [h]
      ring
  simp only [raw,List.map_map,Function.comp_def,wordEval,ct]
  calc
    _ = (P.map (fun p => (1-ε)*(p.1*phaseVal z p.2)+ε*(if freq lam p.2=0 then p.1 else 0))).sum :=
      congrArg List.sum (List.map_congr_left hterm)
    _ = _ := by rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left]

#print axioms legal_sound
#print axioms phaseVal_eq_of_freq_eq
#print axioms word_expectation
end CyclePilotWordExpectation
