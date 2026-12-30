import CyclePilotMatrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

noncomputable section
open scoped Matrix BigOperators Matrix.Norms.Operator
open Finset
namespace LocalCapacity
variable {n : Type*} [Fintype n] [DecidableEq n]

def coord (S : Finset n) : Matrix n n ℂ :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

omit [Fintype n] in
lemma coord_star (S : Finset n) : (coord S)ᴴ = coord S := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [coord, hi, Matrix.conjTranspose_apply]
  · simp [coord, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma coord_sq (S : Finset n) : coord S * coord S = coord S := by
  rw [coord, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i ∈ S <;> simp [h]

omit [DecidableEq n] in
lemma mul_star_diag (A : Matrix n n ℂ) (i : n) :
    ((Aᴴ * A) i i).re = ∑ j, Complex.normSq (A j i) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.normSq_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma coord_readout (S : Finset n) (U : Matrix n n ℂ) (i : n) :
    (((coord S * U)ᴴ * (coord S * U)) i i).re =
    ∑ j ∈ S, Complex.normSq (U j i) := by
  rw [mul_star_diag]
  simp only [coord, Matrix.diagonal_mul]
  simp [apply_ite]

theorem column_identity (S : Finset n) (P U : Matrix n n ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P)
    (hs : coord S * P = P) (hu : Uᴴ * U = 1)
    (hc : P * U = U * P) (i : n) :
    (∑ j ∈ S, Complex.normSq (U j i)) =
      (P i i).re + ∑ j, Complex.normSq (((coord S - P) * U) j i) := by
  have hps : P * coord S = P := by
    have h := congrArg Matrix.conjTranspose hs
    simpa only [Matrix.conjTranspose_mul, coord_star, hP] using h
  have hq : (coord S-P)*(coord S-P)=coord S-P := by
    calc
      _ = coord S*coord S - coord S*P - P*coord S + P*P := by noncomm_ring
      _ = _ := by rw [coord_sq, hs, hps, hPP]; abel
  have hstar : (coord S-P)ᴴ = coord S-P := by
    rw [Matrix.conjTranspose_sub, coord_star, hP]
  have hpu : Uᴴ * P * U = P := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hu, one_mul]
  have hmat : (coord S*U)ᴴ*(coord S*U) =
      P+((coord S-P)*U)ᴴ*((coord S-P)*U) := by
    rw [Matrix.conjTranspose_mul, coord_star, Matrix.conjTranspose_mul, hstar]
    simp only [Matrix.mul_assoc]
    have h1 : coord S * (coord S * U) = coord S * U := by
      rw [← Matrix.mul_assoc, coord_sq]
    have h2 : (coord S-P)*((coord S-P)*U)=(coord S-P)*U := by
      rw [← Matrix.mul_assoc, hq]
    rw [h1,h2, sub_mul, mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ P U, hpu]
    abel
  rw [← coord_readout S U i, hmat, Matrix.add_apply, Complex.add_re, mul_star_diag]

theorem column_lower (S : Finset n) (P U : Matrix n n ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P)
    (hs : coord S * P = P) (hu : Uᴴ * U = 1)
    (hc : P * U = U * P) (i : n) :
    (P i i).re ≤ (∑ j ∈ S, Complex.normSq (U j i)) := by
  rw [column_identity S P U hP hPP hs hu hc i]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

lemma evolution_unitary (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (CyclePilotMatrix.evolution H t)ᴴ * CyclePilotMatrix.evolution H t = 1 := by
  let A : Matrix n n ℂ := (Complex.I * (t : ℂ)) • H
  have ha : Aᴴ = -A := by
    simp [A, Matrix.conjTranspose_smul, hH.eq]
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  rw [← Matrix.exp_conjTranspose, ha]
  have hx := NormedSpace.exp_add_of_commute (Commute.refl A).neg_left
  simp only [neg_add_cancel, NormedSpace.exp_zero] at hx
  exact hx.symm

lemma evolution_commutes (H P : Matrix n n ℂ) (hc : Commute P H) (t : ℝ) :
    P * CyclePilotMatrix.evolution H t = CyclePilotMatrix.evolution H t * P :=
  (hc.smul_right (Complex.I * (t : ℂ))).exp_right.eq

theorem physical_column_identity (S : Finset n) (P H : Matrix n n ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hs : coord S * P = P)
    (hH : H.IsHermitian) (hc : Commute P H) (t : ℝ) (i : n) :
    (∑ j ∈ S, Complex.normSq (CyclePilotMatrix.evolution H t j i)) =
      (P i i).re + ∑ j, Complex.normSq (((coord S - P) * CyclePilotMatrix.evolution H t) j i) :=
  column_identity S P _ hP hPP hs (evolution_unitary H hH t) (evolution_commutes H P hc t) i

theorem averaged_column_lower {K : Type*} [Fintype K]
    (S : Finset n) (P H : Matrix n n ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hs : coord S * P = P)
    (hH : H.IsHermitian) (hc : Commute P H)
    (t w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (i : n) :
    (P i i).re ≤ ∑ j ∈ S, ∑ k, w k *
      Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) := by
  calc
    _ = ∑ k, w k * (P i i).re := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ k, w k * ∑ j ∈ S, Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (column_lower S P _ hP hPP hs (evolution_unitary H hH (t k))
          (evolution_commutes H P hc (t k)) i) (hw k)
    _ = _ := by simp_rw [mul_sum]; rw [sum_comm]

theorem uniform_column_bound {K : Type*} [Fintype K]
    (S : Finset n) (P H : Matrix n n ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hs : coord S * P = P)
    (hH : H.IsHermitian) (hc : Commute P H)
    (t w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hm : ∀ i j, ∑ k, w k * Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) =
      1 / (Fintype.card n : ℝ)) (i : n) :
    (P i i).re ≤ (S.card : ℝ) / (Fintype.card n : ℝ) := by
  convert averaged_column_lower S P H hP hPP hs hH hc t w hw hw1 i using 1
  simp [hm, div_eq_mul_inv]

lemma trace_rank (P : Matrix n n ℂ) (hPP : P * P = P) :
    P.trace = (Module.finrank ℂ (LinearMap.range P.toLin') : ℂ) := by
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin' * P.toLin' = P.toLin'
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hPP]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace]

theorem uniform_rank_bound {K : Type*} [Fintype K]
    (S : Finset n) (P H : Matrix n n ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hs : coord S * P = P)
    (hH : H.IsHermitian) (hc : Commute P H)
    (t w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hm : ∀ i j, ∑ k, w k * Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) =
      1 / (Fintype.card n : ℝ)) :
    (Module.finrank ℂ (LinearMap.range P.toLin') : ℝ) ≤
      (S.card : ℝ)^2 / (Fintype.card n : ℝ) := by
  have hr := congrArg Complex.re (trace_rank P hPP)
  have hz (i : n) (hi : i ∉ S) : P i i = 0 := by
    have he := congrArg (fun M : Matrix n n ℂ => M i i) hs
    simpa [coord, Matrix.diagonal_mul, hi] using he.symm
  have hsum : (∑ i, (P i i).re) = ∑ i ∈ S, (P i i).re := by
    symm
    apply sum_subset (subset_univ S)
    intro i _ hi
    simp [hz i hi]
  change Complex.reLm (∑ i, P i i) = _ at hr
  rw [map_sum] at hr
  have hr2 : (∑ i, (P i i).re) = (Module.finrank ℂ (LinearMap.range P.toLin') : ℝ) := by
    simpa using hr
  rw [← hr2, hsum]
  calc
    _ ≤ ∑ i ∈ S, (S.card : ℝ) / (Fintype.card n : ℝ) :=
      sum_le_sum fun i _ => uniform_column_bound S P H hP hPP hs hH hc t w hw hw1 hm i
    _ = _ := by simp [pow_two, div_eq_mul_inv, mul_assoc]

/-- Soft spectral-capacity certificate: the diagonal observable D is
dominated by a conserved observable X, with an explicit Gram remainder. -/
theorem weighted_identity (d : n → ℝ) (X R U : Matrix n n ℂ)
    (hD : Matrix.diagonal (fun j => (d j : ℂ)) = X + Rᴴ * R)
    (hu : Uᴴ * U = 1) (hc : Commute X U) (i : n) :
    (∑ j, d j * Complex.normSq (U j i)) =
      (X i i).re + ∑ j, Complex.normSq ((R * U) j i) := by
  let D := Matrix.diagonal (fun j => (d j : ℂ))
  have hread : ((Uᴴ * (D * U)) i i).re = ∑ j, d j * Complex.normSq (U j i) := by
    rw [Matrix.mul_apply]
    simp [D, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    apply sum_congr rfl
    intro j _
    ring
  have hxu : Uᴴ * (X * U) = X := by
    rw [hc.eq, ← Matrix.mul_assoc, hu, one_mul]
  have hmat : Uᴴ * (D * U) = X + (R*U)ᴴ * (R*U) := by
    change Uᴴ * (Matrix.diagonal (fun j => (d j : ℂ)) * U) = _
    rw [hD, add_mul, mul_add, hxu, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hread, hmat, Matrix.add_apply, Complex.add_re, mul_star_diag]

theorem weighted_uniform_bound {K : Type*} [Fintype K]
    (d : n → ℝ) (X R H : Matrix n n ℂ)
    (hD : Matrix.diagonal (fun j => (d j : ℂ)) = X + Rᴴ * R)
    (hH : H.IsHermitian) (hc : Commute X H)
    (t w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hm : ∀ i j, ∑ k, w k * Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) =
      1 / (Fintype.card n : ℝ)) (i : n) :
    (X i i).re ≤ (∑ j, d j) / (Fintype.card n : ℝ) := by
  have he (k : K) : (X i i).re ≤ ∑ j, d j *
      Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) := by
    rw [weighted_identity d X R _ hD (evolution_unitary H hH _) (evolution_commutes H X hc _) i]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  calc
    _ = ∑ k, w k * (X i i).re := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ k, w k * ∑ j, d j * Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (he k) (hw k)
    _ = ∑ j, d j * ∑ k, w k * Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [hm, div_eq_mul_inv, sum_mul]

/-- On a saturated soft capacity constraint, every positive-mass
sample must be an exact zero of the compressed amplitude. -/
theorem weighted_saturation {K : Type*} [Fintype K]
    (d : n → ℝ) (X R H : Matrix n n ℂ)
    (hD : Matrix.diagonal (fun j => (d j : ℂ)) = X + Rᴴ * R)
    (hH : H.IsHermitian) (hc : Commute X H)
    (t w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hm : ∀ i j, ∑ k, w k * Complex.normSq (CyclePilotMatrix.evolution H (t k) j i) =
      1 / (Fintype.card n : ℝ))
    (i : n) (hsat : (X i i).re = (∑ j, d j) / (Fintype.card n : ℝ))
    (k : K) (hk : 0 < w k) (j : n) :
    (R * CyclePilotMatrix.evolution H (t k)) j i = 0 := by
  have hid (l : K) := weighted_identity d X R (CyclePilotMatrix.evolution H (t l))
    hD (evolution_unitary H hH _) (evolution_commutes H X hc _) i
  have ha : (∑ l, w l * ∑ a, d a * Complex.normSq (CyclePilotMatrix.evolution H (t l) a i)) =
      (∑ a, d a) / (Fintype.card n : ℝ) := by
    calc
      _ = ∑ a, d a * ∑ l, w l * Complex.normSq (CyclePilotMatrix.evolution H (t l) a i) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by simp [hm, div_eq_mul_inv, sum_mul]
  have hb : (∑ l, w l * ∑ a, Complex.normSq ((R * CyclePilotMatrix.evolution H (t l)) a i)) = 0 := by
    simp_rw [hid, mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul, hsat] at ha
    linarith
  have hnon (l : K) (_ : l ∈ (univ : Finset K)) :
      0 ≤ w l * ∑ a, Complex.normSq ((R * CyclePilotMatrix.evolution H (t l)) a i) :=
    mul_nonneg (hw l) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hz := (sum_eq_zero_iff_of_nonneg hnon).mp hb k (mem_univ k)
  have hzk : (∑ a, Complex.normSq ((R * CyclePilotMatrix.evolution H (t k)) a i)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (ne_of_gt hk)
  have hj := (sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg
    ((R * CyclePilotMatrix.evolution H (t k)) a i))).mp hzk j (mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

#print axioms weighted_saturation
#print axioms weighted_identity
#print axioms weighted_uniform_bound
#print axioms physical_column_identity
#print axioms averaged_column_lower
#print axioms uniform_column_bound
#print axioms trace_rank
#print axioms uniform_rank_bound
#print axioms column_identity
#print axioms column_lower
end LocalCapacity

