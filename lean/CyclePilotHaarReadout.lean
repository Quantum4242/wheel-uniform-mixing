import CyclePilotApproxReverse

/-! Common expectation for any finite mixture of legal unit phases with
strict Haar slack: actual finite positive times, all observables at once. -/
noncomputable section
namespace CyclePilotHaarReadout
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotCharacterWindow
  CyclePilotPhaseSynthesis CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra
  CyclePilotWordExpectation CyclePilotGeneralReadout CyclePilotMomentInterface
  CyclePilotRealHamiltonian CyclePilotApproxReverse

variable {n J K : Type} [Fintype n] [Fintype J] [Fintype K]

def labels (z : J → Phase (n:=n)) (r : n) : Additive (J → Circle) :=
  Additive.ofMul (fun j => z j r)

def evalChar (j : J) : AddChar (Additive (J → Circle)) Circle where
  toFun x := x.toMul j
  map_zero_eq_one' := rfl
  map_add_eq_mul' := fun _ _ => rfl

omit [Fintype J] in
theorem tag_at (z : J → Phase (n:=n)) (w : Word (n:=n)) (j : J) :
    (tag (labels z) w).toMul j = wordPhase (z j) w := by
  simp [tag,labels,wordPhase,Finset.prod_apply]

omit [Fintype J] in
theorem labels_sound (lam : n→ℝ) (z : J → Phase (n:=n))
    (hz : ∀ j, legal lam (z j)) : sound lam (labels z) := by
  intro w hw
  apply Additive.toMul.injective
  funext j
  rw [tag_at]
  exact hz j w hw

private theorem sum_list_fin {α β : Type*} [Fintype β] (L : List α) (f : α → β → ℝ) :
    (L.map (fun x => ∑ j, f x j)).sum = ∑ j, (L.map (fun x => f x j)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,sum_add_distrib]

/-- A single physical time law realizes the entire finite family of
word-coded cosine observables at a finite legal phase barycentre
mixed with an arbitrary strictly positive constant-term slack. -/
theorem family_expectation (lam : n→ℝ) (z : J → Phase (n:=n))
    (hz : ∀ j, legal lam (z j)) (q : J→ℝ) (hq : ∀ j, 0≤q j)
    (hqm : ∑ j,q j=1) (P : K→WordPoly (n:=n)) (ε : ℝ) (he : 0<ε) (he1 : ε≤1) :
    SamplingLaw (fun k => eval (raw lam (P k)))
      (fun k => (1-ε)*(∑ j,q j*wordEval (z j) (P k)) + ε*ct (raw lam (P k))) := by
  classical
  let bigP := (Finset.univ : Finset K).toList.flatMap P
  let Ω := frequencies lam bigP
  let w := rep lam bigP
  have hp (v : ℝ) (hv : v∈Ω) : 0<v := (mem_filter.mp hv).2
  obtain ⟨D,hD,hnD,hm⟩ := positive_phase_density lam (labels z) (labels_sound lam z hz)
    evalChar q hq hqm ε he he1 Ω w hp (rep_frequency lam bigP)
  have hm' (v : ℝ) (hv : v∈Ω) :
      moment D v = (1-ε) * ∑ j,q j*phaseVal (z j) (w v) := by
    simpa [target,ch,evalChar,tag_at,phaseVal] using hm v hv
  refine finitePoly D (fun k => raw lam (P k)) _ (by rw[hD];norm_num) (fun t _ => hnD t) ?_
  intro k
  rw [ct_product_moments,hD,one_mul]
  have hterm (p : ℝ×Word (n:=n)) (hpP : p∈P k) :
      p.1*moment D (freq lam p.2) =
        (1-ε)*(∑ j,q j*(p.1*phaseVal (z j) p.2))+ε*(if freq lam p.2=0 then p.1 else 0) := by
    by_cases h : freq lam p.2=0
    · rw [h,moment_zero,hD]
      simp_rw [fun j => phaseVal_zero_freq lam (z j) (hz j) _ h, mul_one]
      rw [← sum_mul,hqm,one_mul]
      simp
      ring
    · have hpbig : p∈bigP := List.mem_flatMap.mpr ⟨k,by simp,hpP⟩
      have hv := freq_mem lam bigP p hpbig h
      rw [← moment_abs,hm' _ hv]
      have hh (j : J) : phaseVal (z j) (w |freq lam p.2|) = phaseVal (z j) p.2 := by
        by_cases hn : 0≤freq lam p.2
        · apply phaseVal_eq_of_freq_eq lam (z j) (hz j)
          rw [rep_frequency lam bigP _ hv,abs_of_nonneg hn]
        · rw [← phaseVal_neg (z j) p.2]
          apply phaseVal_eq_of_freq_eq lam (z j) (hz j)
          rw [rep_frequency lam bigP _ hv,abs_of_neg (lt_of_not_ge hn),← zero_sub p.2,freq_sub]
          simp [freq]
      simp_rw [hh]
      simp only [h,ite_false,mul_zero,add_zero]
      simp_rw [show ∀ j, q j*(p.1*phaseVal (z j) p.2) = p.1*(q j*phaseVal (z j) p.2) by intro j; ring]
      rw [← mul_sum]
      ring
  simp only [raw,List.map_map,Function.comp_def,wordEval,ct]
  calc
    _ = ((P k).map (fun p => (1-ε)*(∑ j,q j*(p.1*phaseVal (z j) p.2))+
      ε*(if freq lam p.2=0 then p.1 else 0))).sum :=
      congrArg List.sum (List.map_congr_left hterm)
    _ = _ := by
      rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left,sum_list_fin]
      simp only [List.sum_map_mul_left]

variable [DecidableEq n]

/-- Exact physical realization of any finite legal phase barycentre
mixed with strictly positive Haar/zero-frequency mass. -/
theorem physical_haar_expectation (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹ : Matrix n n ℝ))
    (z : J → Phase (n:=n)) (hz : ∀ j, legal lam (z j))
    (q : J→ℝ) (hq : ∀ j, 0≤q j) (hqm : ∑ j,q j=1)
    (ε : ℝ) (he : 0<ε) (he1 : ε≤1) :
    SamplingLaw (mixing H)
      (fun ij => (1-ε)*(∑ j,q j*phaseMix U (z j) ij) + ε*ct (mixingTerms U lam ij)) := by
  have h := family_expectation lam z hz q hq hqm (mixWords U) ε he he1
  have hh : (fun ij => eval (raw lam (mixWords U ij))) = mixing H := by
    funext ij t
    rw [mixWords_raw, ← physical_cosine H U lam hH]
  rw [hh] at h
  simpa only [mixWords_raw,mixWords_phase] using h

#print axioms tag_at
#print axioms labels_sound
#print axioms family_expectation
#print axioms physical_haar_expectation
end CyclePilotHaarReadout
