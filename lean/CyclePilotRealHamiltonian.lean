import CyclePilotPhaseReadout

/-! Actual finite-dimensional real spectral readout. The input is a real
diagonalization witness, with every matrix entry and real eigenvalue
explicit; the output is the physical matrix-exponential probability. -/
noncomputable section
namespace CyclePilotRealHamiltonian
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotCharacterWindow
  CyclePilotPhaseSynthesis CyclePilotPhaseReadout CyclePilotGeneralReadout

variable {n : Type} [Fintype n] [DecidableEq n]

def complexify (A : Matrix n n ℝ) : Matrix n n ℂ := A.map Complex.ofReal

omit [DecidableEq n] in
theorem complexify_mul (A B : Matrix n n ℝ) :
    complexify (A*B) = complexify A * complexify B := by
  ext i j
  simp [complexify, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

omit [Fintype n] in
theorem complexify_one : complexify (1 : Matrix n n ℝ) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [complexify, Matrix.one_apply, h]

omit [Fintype n] in
theorem complexify_diagonal (lam : n → ℝ) :
    complexify (Matrix.diagonal lam) = Matrix.diagonal (fun k => (lam k : ℂ)) := by
  ext i j
  by_cases h : i=j <;> simp [complexify, h]

def complexBasis (U : (Matrix n n ℝ)ˣ) : (Matrix n n ℂ)ˣ :=
  ⟨complexify (U : Matrix n n ℝ), complexify (↑U⁻¹ : Matrix n n ℝ),
    by rw [← complexify_mul, Units.mul_inv, complexify_one],
    by rw [← complexify_mul, Units.inv_mul, complexify_one]⟩

def mixing (H : Matrix n n ℝ) (ij : n × n) (t : ℝ) : ℝ :=
  Complex.normSq (CyclePilotMatrix.evolution (complexify H) t ij.1 ij.2)

def weight (U : (Matrix n n ℝ)ˣ) (ij : n × n) (r : n) : ℝ :=
  (U : Matrix n n ℝ) ij.1 r * (↑U⁻¹ : Matrix n n ℝ) r ij.2

def mixingTerms (U : (Matrix n n ℝ)ˣ) (lam : n → ℝ) (ij : n × n) : Poly :=
  Finset.univ.toList.flatMap (fun r =>
    Finset.univ.toList.map (fun s => (weight U ij r * weight U ij s, lam r-lam s)))

private theorem list_fin_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  conv => rhs; rw [← S.toList_toFinset, List.sum_toFinset _ S.nodup_toList]

private theorem list_flat_sum {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun x => ((f x).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

theorem eval_mixingTerms (U : (Matrix n n ℝ)ˣ) (lam : n → ℝ)
    (ij : n × n) (t : ℝ) :
    eval (mixingTerms U lam ij) t =
      ∑ r, ∑ s, weight U ij r * weight U ij s * Real.cos ((lam r-lam s)*t) := by
  simp only [eval, mixingTerms, list_flat_sum, List.map_map, Function.comp_def, list_fin_sum]

omit [DecidableEq n] in
/-- Squared norm of a finite scalar spectral exponential sum, with
real coefficients, is the exact raw cosine double sum. -/
theorem normSq_cosSum (c lam : n → ℝ) (t : ℝ) :
    Complex.normSq (∑ r, (c r:ℂ)*Complex.exp ((↑(lam r*t):ℂ)*Complex.I)) =
      ∑ r, ∑ s, c r*c s*Real.cos ((lam r-lam s)*t) := by
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  rw [sub_mul, Real.cos_sub]
  ring

/-- The exact real spectral witness suffices: no separate probability
cosine-expansion premise, and no assumed matrix exponential formula. -/
theorem physical_cosine (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ) (lam : n → ℝ)
    (hH : H = (U : Matrix n n ℝ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix n n ℝ))
    (ij : n × n) (t : ℝ) :
    mixing H ij t = eval (mixingTerms U lam ij) t := by
  have hC : complexify H =
      (complexBasis U : Matrix n n ℂ) * Matrix.diagonal (fun k => (lam k : ℂ)) *
        (↑(complexBasis U)⁻¹ : Matrix n n ℂ) := by
    rw [hH, complexify_mul, complexify_mul, complexify_diagonal]
    rfl
  rw [mixing, CyclePilotMatrix.evolution_entry _ _ _ hC, eval_mixingTerms,
    ← normSq_cosSum]
  congr 1
  apply sum_congr rfl
  intro k hk
  change (↑((U : Matrix n n ℝ) ij.1 k) : ℂ) *
      Complex.exp (Complex.I * (t:ℂ) * (lam k:ℂ)) *
        (↑((↑U⁻¹ : Matrix n n ℝ) k ij.2) : ℂ) =
      (↑(weight U ij k):ℂ) * Complex.exp ((↑(lam k*t):ℂ)*Complex.I)
  rw [show Complex.I*(t:ℂ)*(lam k:ℂ) = (↑(lam k*t):ℂ)*Complex.I by push_cast; ring]
  simp only [weight, Complex.ofReal_mul]
  ring

variable {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G]

/-- Real-diagonalized physical Hamiltonian, finite phase certificate, and
exact coefficient constraints imply common strictly positive sample times
for all physical transition norm-squares. -/
theorem physical_phase_law (H : Matrix n n ℝ) (U : (Matrix n n ℝ)ˣ)
    (lam : n → ℝ)
    (hH : H = (U : Matrix n n ℝ) * Matrix.diagonal lam * (↑U⁻¹ : Matrix n n ℝ))
    (a : I → ℝ) (g : I → G) (hs : sound a g)
    (χ : J → AddChar G Circle) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hqm : ∑ j, q j = 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (Ω : Finset ℝ) (w : ℝ → I → ℤ)
    (hpos : ∀ v ∈ Ω, 0 < v) (hw : ∀ v ∈ Ω, freq a (w v) = v)
    (desired : n × n → ℝ)
    (hcover : ∀ ij, ∀ p ∈ mixingTerms U lam ij, p.2 ≠ 0 → |p.2| ∈ Ω)
    (htarget : ∀ ij, ((mixingTerms U lam ij).map (fun p => p.1 *
      (if p.2 = 0 then 1 else target g χ q ε w |p.2|))).sum = desired ij) :
    SamplingLaw (mixing H) desired :=
  finite_phase_law a g hs χ q hq hqm ε hε hε1 Ω w hpos hw
    (mixingTerms U lam) (mixing H) desired
    (physical_cosine H U lam hH) hcover htarget

#print axioms normSq_cosSum
#print axioms physical_cosine
#print axioms physical_phase_law
end CyclePilotRealHamiltonian
