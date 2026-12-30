import CyclePilotWeighted

/-! Signed real-frequency finite cosine arithmetic. Zero frequency is
tested as equality of actual real frequencies, not symbolic labels.
No merging of repeated positive terms is needed. -/
noncomputable section
namespace CyclePilotCosineAlgebra
open Finset CyclePilotWeighted CyclePilotCorrelation
abbrev Raw := ℝ × ℝ
abbrev Poly := List Raw

def eval (P : Poly) (t : ℝ) : ℝ :=
  (P.map (fun p => p.1 * Real.cos (p.2*t))).sum

def ct (P : Poly) : ℝ :=
  (P.map (fun p => if p.2 = 0 then p.1 else 0)).sum

def positiveTerms : Poly → List (ℝ × CyclePilotReal.PosFreq)
  | [] => []
  | p :: P => if h : p.2 = 0 then positiveTerms P
    else (p.1, ⟨|p.2|, abs_pos.mpr h⟩) :: positiveTerms P

/-- Normalization into the already verified real positive-frequency API. -/
theorem eval_normalize (P : Poly) (t : ℝ) :
    eval P t = CyclePilotReal.cosPoly (ct P) (positiveTerms P) t := by
  induction P with
  | nil => simp [eval, ct, positiveTerms, CyclePilotReal.cosPoly]
  | cons p P ih =>
    have he : Real.cos (|p.2| * t) = Real.cos (p.2*t) := by
      by_cases h : 0 ≤ p.2
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h), neg_mul, Real.cos_neg]
    by_cases h : p.2 = 0
    · simp [eval, ct, positiveTerms, CyclePilotReal.cosPoly, h] at ih ⊢
      linarith
    · simp [eval, ct, positiveTerms, CyclePilotReal.cosPoly, h, he] at ih ⊢
      linarith

def pair (p q : Raw) : Poly :=
  [(p.1*q.1/2, p.2+q.2), (p.1*q.1/2, p.2-q.2)]

def product (P Q : Poly) : Poly :=
  P.flatMap (fun p => Q.flatMap (pair p))

theorem eval_append (P Q : Poly) (t : ℝ) :
    eval (P ++ Q) t = eval P t + eval Q t := by
  simp [eval]

theorem eval_pair (p q : Raw) (t : ℝ) :
    eval (pair p q) t = (p.1 * Real.cos (p.2*t)) * (q.1 * Real.cos (q.2*t)) := by
  simp only [pair, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

private theorem eval_row (p : Raw) (Q : Poly) (t : ℝ) :
    eval (Q.flatMap (pair p)) t = (p.1 * Real.cos (p.2*t)) * eval Q t := by
  induction Q with
  | nil => simp [eval]
  | cons q Q ih =>
    rw [List.flatMap_cons, eval_append, eval_pair, ih]
    simp only [eval, List.map_cons, List.sum_cons, mul_add]

/-- Exact multiplication, by the two-term cosine product identity. -/
theorem eval_product (P Q : Poly) (t : ℝ) :
    eval (product P Q) t = eval P t * eval Q t := by
  induction P with
  | nil => simp [product, eval]
  | cons p P ih =>
    change eval ((Q.flatMap (pair p)) ++ product P Q) t =
      eval (p :: P) t * eval Q t
    rw [eval_append, eval_row, ih]
    simp only [eval, List.map_cons, List.sum_cons, add_mul]

variable {N : ℕ} [NeZero N]

/-- Raw exact finite cosine list for physical cycle difference moments. -/
def correlationTerms (d : ZMod N) : Poly :=
  Finset.univ.toList.map (fun k => (1, lam (k+d) - lam k))

theorem eval_correlationTerms (d : ZMod N) (t : ℝ) :
    eval (correlationTerms d) t = R d t := by
  unfold eval correlationTerms R
  simp only [List.map_map, Function.comp_def, one_mul, mul_comm]
  conv => rhs; rw [← Finset.univ.toList_toFinset, List.sum_toFinset _ Finset.univ.nodup_toList]

/-- The same positive frequency list is built from the density and all
density–correlation products. Hence no abstract frequency-list premise. -/
theorem finiteUniform_poly (hn : 3 ≤ N) (P : Poly)
    (hc : 0 < ct P) (hd : ∀ t, 0 < t → 0 ≤ eval P t)
    (hz : ∀ d : ZMod N, d ≠ 0 → ct (product P (correlationTerms d)) = 0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  classical
  let qs := fun d : {d : ZMod N // d ≠ 0} => positiveTerms (product P (correlationTerms d.val))
  let S := (positiveTerms P).map Prod.snd ++
    Finset.univ.toList.flatMap (fun d => (qs d).map Prod.snd)
  apply finiteUniform hn S (eval P) (ct P) (positiveTerms P) qs hc hd
  · exact eval_normalize P
  · intro d t
    rw [← eval_correlationTerms, ← eval_product, eval_normalize, hz d.val d.property]
  · intro p hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro d p hp
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨d, by simp, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

#print axioms eval_normalize
#print axioms eval_product
#print axioms eval_correlationTerms
#print axioms finiteUniform_poly
end CyclePilotCosineAlgebra
