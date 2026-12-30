import CyclePilotWordSmall
import CyclePilotApproxCriterion

/-! Unconditional approximate phase converse via one squared-error
word polynomial and arbitrarily small positive-slack expectation. -/
noncomputable section
namespace CyclePilotApproxReverse
open Finset CyclePilotCosineAlgebra CyclePilotCharacterWindow CyclePilotWindowConnect
  CyclePilotRealHamiltonian CyclePilotPhaseCriterion CyclePilotWordPhaseAlgebra
  CyclePilotWordSmall CyclePilotApproxCriterion

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem list_fin_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  conv => rhs; rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]

private theorem list_flat_sum {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun x => ((f x).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

def mixWords (U : (Matrix n n ℝ)ˣ) (ij : n×n) : WordPoly (n:=n) :=
  Finset.univ.toList.flatMap (fun r => Finset.univ.toList.map
    (fun s => (weight U ij r*weight U ij s,singleWord r 1-singleWord s 1)))

theorem mixWords_raw (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ) (ij : n×n) :
    raw lam (mixWords U ij) = mixingTerms U lam ij := by
  simp [raw,mixWords,mixingTerms,List.map_flatMap,List.map_map,Function.comp_def, freq_sub, freq_single]

omit [DecidableEq n] in
private theorem wordPhase_single (z : Phase (n:=n)) (r : n) :
    wordPhase z (singleWord r 1) = z r := by
  unfold wordPhase
  rw [prod_eq_single r]
  · simp [singleWord]
  · intro s hs hne
    simp [singleWord,hne]
  · simp

private theorem phaseVal_diff (z : Phase (n:=n)) (r s : n) :
    phaseVal z (singleWord r 1-singleWord s 1) = phasePair z r s := by
  unfold phaseVal phasePair
  rw [wordPhase_sub,wordPhase_single,wordPhase_single,div_eq_mul_inv (z r) (z s),
    Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem mixWords_phase (U : (Matrix n n ℝ)ˣ) (z : Phase (n:=n)) (ij : n×n) :
    wordEval z (mixWords U ij) = phaseMix U z ij := by
  rw [phaseMix_pair]
  simp only [wordEval,mixWords,list_flat_sum,List.map_map,Function.comp_def,list_fin_sum,phaseVal_diff]

def centeredWords (U : (Matrix n n ℝ)ˣ) (desired : n×n→ℝ) (ij : n×n) : WordPoly (n:=n) :=
  mixWords U ij ++ [(-desired ij,0)]

def errorWords (U : (Matrix n n ℝ)ˣ) (desired : n×n→ℝ) : WordPoly (n:=n) :=
  Finset.univ.toList.flatMap (fun ij => wordProduct (centeredWords U desired ij) (centeredWords U desired ij))

theorem errorWords_phase_zero (U : (Matrix n n ℝ)ˣ) (z : Phase (n:=n))
    (desired : n×n→ℝ) (hz : ExactPhase U desired z) :
    wordEval z (errorWords U desired) = 0 := by
  rw [wordEval,errorWords,list_flat_sum,list_fin_sum]
  apply sum_eq_zero
  intro ij hij
  change wordEval z (wordProduct (centeredWords U desired ij) (centeredWords U desired ij)) = 0
  rw [wordEval_product,centeredWords,wordEval_append,mixWords_phase,hz ij]
  simp [wordEval,phaseVal_zero]

theorem errorWords_real (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (t : ℝ) :
    eval (raw lam (errorWords U desired)) t =
      ∑ ij, (mixing H ij t-desired ij)^2 := by
  simp only [eval,raw,errorWords,List.map_map,Function.comp_def,list_flat_sum,list_fin_sum]
  apply sum_congr rfl
  intro ij hij
  have hh : ((wordProduct (centeredWords U desired ij) (centeredWords U desired ij)).map
      (fun x => x.1 * Real.cos (freq lam x.2 * t))).sum =
      eval (raw lam (wordProduct (centeredWords U desired ij) (centeredWords U desired ij))) t := by
    simp [eval,raw,List.map_map,Function.comp_def]
  rw [hh]
  rw [raw_product,eval_product,centeredWords,raw_append,eval_append,mixWords_raw,← physical_cosine H U lam hH]
  simp [eval,raw,freq,pow_two,sub_eq_add_neg]

theorem approx_phase_sufficient (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) (h : ∃ z, legal lam z ∧ ExactPhase U desired z) :
    ApproxTime H desired := by
  obtain ⟨z,hz,hphase⟩ := h
  intro δ hd
  obtain ⟨t,ht,htiny⟩ := zero_phase_small lam z hz (errorWords U desired)
    (errorWords_phase_zero U z desired hphase) (δ^2) (by positivity)
  rw [errorWords_real H U lam hH] at htiny
  refine ⟨t,ht,?_⟩
  intro ij
  have hh := single_le_sum (f := fun ij => (mixing H ij t - desired ij)^2)
    (fun x _ => sq_nonneg _) (mem_univ ij)
  have hs : (mixing H ij t-desired ij)^2 < δ^2 := lt_of_le_of_lt hh htiny
  exact (sq_lt_sq₀ (abs_nonneg _) hd.le).mp (by simpa [sq_abs] using hs)

theorem approx_iff_legal_phase (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n→ℝ)
    (hH : H = (U : Matrix n n ℝ)*Matrix.diagonal lam*(↑U⁻¹:Matrix n n ℝ))
    (desired : n×n→ℝ) :
    ApproxTime H desired ↔ ∃ z, legal lam z ∧ ExactPhase U desired z :=
  ⟨approx_phase_necessary H U lam hH desired,approx_phase_sufficient H U lam hH desired⟩

#print axioms errorWords_real
#print axioms approx_phase_sufficient
#print axioms approx_iff_legal_phase
end CyclePilotApproxReverse
