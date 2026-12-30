import CyclePilotPhaseCriterion

/-! Word-coded cosine polynomials: the same formal polynomial has both
actual real-frequency evaluation and a legal unit-phase evaluation.
Products use the genuine character identity, not independent moments. -/
noncomputable section
namespace CyclePilotWordPhaseAlgebra
open Finset CyclePilotCosineAlgebra CyclePilotCharacterWindow CyclePilotPhaseCriterion

variable {n : Type} [Fintype n]

abbrev Word := n → ℤ
abbrev WordPoly := List (ℝ × Word (n := n))

def wordPhase (z : Phase (n:=n)) (w : Word (n:=n)) : Circle :=
  ∏ r, z r ^ w r

def phaseVal (z : Phase (n:=n)) (w : Word (n:=n)) : ℝ :=
  (wordPhase z w : ℂ).re

theorem wordPhase_add (z : Phase (n:=n)) (u v : Word (n:=n)) :
    wordPhase z (u+v) = wordPhase z u * wordPhase z v := by
  simp [wordPhase, Pi.add_apply, zpow_add, prod_mul_distrib]

theorem wordPhase_sub (z : Phase (n:=n)) (u v : Word (n:=n)) :
    wordPhase z (u-v) = wordPhase z u / wordPhase z v := by
  simp only [wordPhase, Pi.sub_apply, zpow_sub, prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv]

theorem phaseVal_zero (z : Phase (n:=n)) : phaseVal z 0 = 1 := by
  simp [phaseVal, wordPhase]

theorem phaseVal_zero_freq (lam : n→ℝ) (z : Phase (n:=n)) (hz : legal lam z)
    (w : Word (n:=n)) (hw : freq lam w=0) : phaseVal z w=1 := by
  unfold phaseVal wordPhase
  rw [hz w hw, Circle.coe_one, Complex.one_re]

/-- Exact cosine product identity for genuine unit phases. -/
theorem phaseVal_product (z : Phase (n:=n)) (u v : Word (n:=n)) :
    phaseVal z u * phaseVal z v =
      (phaseVal z (u+v)+phaseVal z (u-v))/2 := by
  unfold phaseVal
  rw [wordPhase_add, wordPhase_sub, div_eq_mul_inv (wordPhase z u) (wordPhase z v), Circle.coe_mul, Circle.coe_mul,
    Circle.coe_inv_eq_conj, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

def raw (lam : n→ℝ) (P : WordPoly (n:=n)) : Poly :=
  P.map (fun p => (p.1, freq lam p.2))

def wordEval (z : Phase (n:=n)) (P : WordPoly (n:=n)) : ℝ :=
  (P.map (fun p => p.1 * phaseVal z p.2)).sum

def wordPair (p q : ℝ × Word (n:=n)) : WordPoly (n:=n) :=
  [(p.1*q.1/2,p.2+q.2), (p.1*q.1/2,p.2-q.2)]

def wordProduct (P Q : WordPoly (n:=n)) : WordPoly (n:=n) :=
  P.flatMap (fun p => Q.flatMap (wordPair p))

theorem raw_append (lam : n→ℝ) (P Q : WordPoly (n:=n)) :
    raw lam (P++Q) = raw lam P ++ raw lam Q := by simp [raw]

theorem raw_product (lam : n→ℝ) (P Q : WordPoly (n:=n)) :
    raw lam (wordProduct P Q) = product (raw lam P) (raw lam Q) := by
  simp [raw,wordProduct,wordPair,product,pair,List.map_flatMap,List.flatMap_map,
    freq_add,freq_sub]

theorem wordEval_append (z : Phase (n:=n)) (P Q : WordPoly (n:=n)) :
    wordEval z (P++Q) = wordEval z P + wordEval z Q := by simp [wordEval]

private theorem wordEval_pair (z : Phase (n:=n)) (p q : ℝ × Word (n:=n)) :
    wordEval z (wordPair p q) = (p.1*phaseVal z p.2)*(q.1*phaseVal z q.2) := by
  simp only [wordEval,wordPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  calc
    _ = p.1*q.1*((phaseVal z (p.2+q.2)+phaseVal z (p.2-q.2))/2) := by ring
    _ = _ := by rw [← phaseVal_product]; ring

private theorem wordEval_row (z : Phase (n:=n)) (p : ℝ × Word (n:=n)) (Q : WordPoly (n:=n)) :
    wordEval z (Q.flatMap (wordPair p)) = (p.1*phaseVal z p.2)*wordEval z Q := by
  induction Q with
  | nil => simp [wordEval]
  | cons q Q ih =>
    rw [List.flatMap_cons,wordEval_append,wordEval_pair,ih]
    simp only [wordEval,List.map_cons,List.sum_cons,mul_add]

theorem wordEval_product (z : Phase (n:=n)) (P Q : WordPoly (n:=n)) :
    wordEval z (wordProduct P Q) = wordEval z P * wordEval z Q := by
  induction P with
  | nil => simp [wordProduct,wordEval]
  | cons p P ih =>
    change wordEval z ((Q.flatMap (wordPair p)) ++ wordProduct P Q) = wordEval z (p::P)*wordEval z Q
    rw [wordEval_append,wordEval_row,ih]
    simp only [wordEval,List.map_cons,List.sum_cons,add_mul]

/-- A finite nonnegative normalized time law with a strictly small
expectation of a scalar observable has one actual strictly small time. -/
theorem exists_small_time (F : ℝ→ℝ) (m δ : ℝ)
    (h : CyclePilotGeneralReadout.SamplingLaw (fun _ : Unit => F) (fun _ => m))
    (hm : m<δ) : ∃ t, 0<t ∧ F t<δ := by
  obtain ⟨T,q,hT,ht,hq,hn,he⟩ := h
  by_contra hno
  have hb (t : ℝ) (htT : t∈T) : δ ≤ F t := by
    by_contra hh
    exact hno ⟨t,ht t htT,lt_of_not_ge hh⟩
  have hle : (T.map (fun t => q t*δ)).sum ≤ (T.map (fun t => q t*F t)).sum := by
    exact List.sum_le_sum (fun t htT => mul_le_mul_of_nonneg_left (hb t htT) (hq t htT))
  rw [List.sum_map_mul_right, hn, one_mul, he ()] at hle
  linarith

#print axioms phaseVal_product
#print axioms raw_product
#print axioms wordEval_product
#print axioms exists_small_time
end CyclePilotWordPhaseAlgebra
