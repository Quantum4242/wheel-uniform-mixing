import CyclePilotFourier
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

noncomputable section
open scoped Matrix BigOperators
open Matrix Finset CyclePilotFourier
namespace WheelSpectrum
variable {n : ℕ} [NeZero n]
abbrev V (n : ℕ) := Unit ⊕ ZMod n

def H : Matrix (V n) (V n) ℂ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) CyclePilotFourier.adj

def LF : Matrix (V n) (V n) ℂ := Matrix.fromBlocks 1 0 0 CyclePilotFourier.F
def LG : Matrix (V n) (V n) ℂ := Matrix.fromBlocks 1 0 0 CyclePilotFourier.G

lemma lf_lg : (LF : Matrix (V n) (V n) ℂ)*LG=1 := by
  simp [LF,LG,Matrix.fromBlocks_multiply,FG,Matrix.fromBlocks_one]

def Q : Matrix (V n) (V n) ℂ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ j => if j=0 then (n:ℂ) else 0)
    (Matrix.of fun i _ => if i=0 then 1 else 0) (Matrix.diagonal eigenvalue)

theorem H_LF (hn : 3≤n) : (H : Matrix (V n) (V n) ℂ)*LF=LF*Q := by
  simp only [H,LF,Q,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,
    add_zero,Matrix.mul_one,Matrix.one_mul]
  congr 1
  · ext i j
    simp [Matrix.mul_apply,F, mul_comm _ j, characterSum]
  · ext i j
    simp [Matrix.mul_apply, F, mul_comm i _, χ]
  · exact adj_mul_F hn

def D (q : ℂ) : V n → ℂ
  | Sum.inl _ => 1+q
  | Sum.inr j => if j=0 then 1-q else eigenvalue j

def E (q : ℂ) : Matrix (V n) (V n) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _=>q-1) (Matrix.of fun _ j=>if j=0 then -q-1 else 0)
    (Matrix.of fun i _=>if i=0 then 1 else 0) 1

def EI (q : ℂ) : Matrix (V n) (V n) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _=>1/(2*q)) (Matrix.of fun _ j=>if j=0 then (q+1)/(2*q) else 0)
    (Matrix.of fun i _=>if i=0 then -1/(2*q) else 0)
    (Matrix.diagonal fun i=>if i=0 then (q-1)/(2*q) else 1)

lemma E_EI (q : ℂ) (hq : q≠0) : (E (n:=n) q)*EI q=1 := by
  rw [E,EI,Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · ext i j
    simp [Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply]
    field_simp
    ring
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hj:j=0 <;> simp [hj]
    field_simp
    ring
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul]
    by_cases hi:i=0 <;> simp [hi] <;> field_simp
    <;> ring
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_mul,Matrix.diagonal_apply,Matrix.one_apply]
    by_cases hi:i=0 <;> by_cases hj:j=0 <;> subst_vars <;> simp_all [eq_comm]
    field_simp
    ring

lemma eigenvalue_zero : eigenvalue (0 : ZMod n) = 2 := by simp [eigenvalue]; norm_num

lemma Q_E (q : ℂ) (hq : q^2=(n:ℂ)+1) :
    (Q : Matrix (V n) (V n) ℂ)*E q = E q * Matrix.diagonal (D q) := by
  have hd : Matrix.diagonal (D (n:=n) q) =
    Matrix.fromBlocks (Matrix.diagonal fun _ : Unit=>1+q) 0 0
      (Matrix.diagonal fun j : ZMod n=> if j=0 then 1-q else eigenvalue j) := by
    rw [Matrix.fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> rfl
  rw [Q,E,hd,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_one,
    Matrix.one_mul]
  congr 1
  · ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    simp
    linear_combination -hq
  · ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj:j=0 <;> simp [hj]
    linear_combination -hq
  · ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hi:i=0 <;> simp [hi,eigenvalue_zero] <;> ring
  · ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
    by_cases hi:i=0 <;> by_cases hj:j=0 <;> subst_vars <;>
      simp_all [eigenvalue_zero, eq_comm] <;> ring

def B (q : ℂ) : Matrix (V n) (V n) ℂ := LF * E q
def BI (q : ℂ) : Matrix (V n) (V n) ℂ := EI q * LG

lemma B_BI (q : ℂ) (hq:q≠0) : (B (n:=n) q)*BI q=1 := by
  rw [B,BI,Matrix.mul_assoc,←Matrix.mul_assoc (E q),E_EI q hq,Matrix.one_mul,lf_lg]

def wheelBasis (q : ℂ) (hq:q≠0) : (Matrix (V n) (V n) ℂ)ˣ :=
  ⟨B q,BI q,B_BI q hq,mul_eq_one_comm.mp (B_BI q hq)⟩

theorem wheel_diag (hn:3≤n) (q:ℂ) (hq:q≠0) (h2:q^2=(n:ℂ)+1) :
    (H : Matrix (V n) (V n) ℂ) = (wheelBasis (n:=n) q hq : Matrix (V n) (V n) ℂ) *
    Matrix.diagonal (D q) * (↑(wheelBasis (n:=n) q hq)⁻¹ : Matrix (V n) (V n) ℂ) := by
  change H = B q * Matrix.diagonal (D q) * BI q
  have hh : (H : Matrix (V n) (V n) ℂ)*B q = B q * Matrix.diagonal (D q) := by
    rw [B,← Matrix.mul_assoc,H_LF hn, Matrix.mul_assoc,Q_E q h2,← Matrix.mul_assoc]
  rw [←hh,Matrix.mul_assoc,B_BI q hq,Matrix.mul_one]

theorem B_blocks (q : ℂ) : B (n:=n) q =
    Matrix.fromBlocks (Matrix.of fun _ _=>q-1)
      (Matrix.of fun _ j=>if j=0 then -q-1 else 0)
      (Matrix.of fun _ _=>1) CyclePilotFourier.F := by
  rw [B,LF,E,Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.mul_one]
  congr 1
  ext i j
  simp [Matrix.mul_apply,F,χ]

theorem BI_blocks (q : ℂ) : BI (n:=n) q =
    Matrix.fromBlocks (Matrix.of fun _ _=>1/(2*q))
      (Matrix.of fun _ _=>((q+1)/(2*q))*(n:ℂ)⁻¹)
      (Matrix.of fun i _=>if i=0 then -1/(2*q) else 0)
      (Matrix.diagonal (fun i=>if i=0 then (q-1)/(2*q) else 1) *
      CyclePilotFourier.G) := by
  rw [BI,LG,EI,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  congr 1
  ext i j
  simp [Matrix.mul_apply,G,χ,ite_mul]

theorem readout (hn:3≤n) (q:ℂ) (hq:q≠0) (h2:q^2=(n:ℂ)+1) (t:ℝ) (i j : V n) :
    CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t i j =
      ∑ k, B q i k * Complex.exp (Complex.I * (t:ℂ) * D q k) * BI q k j :=
  CyclePilotMatrix.evolution_entry H (wheelBasis q hq) (D q) (wheel_diag hn q hq h2) t i j

def phase (t : ℝ) (a : ℂ) : ℂ := Complex.exp (Complex.I * (t:ℂ) * a)

theorem rim_hub (hn:3≤n) (q:ℂ) (hq:q≠0) (h2:q^2=(n:ℂ)+1) (t:ℝ) (i:ZMod n) :
    CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t (.inr i) (.inl ()) =
      (phase t (1+q)-phase t (1-q))/(2*q) := by
  rw [readout hn q hq h2, B_blocks, BI_blocks, Fintype.sum_sum_type]
  simp [D,F,χ,phase, mul_ite]
  ring

theorem hub_hub (hn:3≤n) (q:ℂ) (hq:q≠0) (h2:q^2=(n:ℂ)+1) (t:ℝ) :
    CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t (.inl ()) (.inl ()) =
      ((q-1)*phase t (1+q)+(q+1)*phase t (1-q))/(2*q) := by
  rw [readout hn q hq h2, B_blocks, BI_blocks, Fintype.sum_sum_type]
  simp [D,phase, ite_mul, mul_ite]
  ring

theorem hub_rim (hn:3≤n) (q:ℂ) (hq:q≠0) (h2:q^2=(n:ℂ)+1) (t:ℝ) (j:ZMod n) :
    CyclePilotMatrix.evolution (H : Matrix (V n) (V n) ℂ) t (.inl ()) (.inr j) =
      (phase t (1+q)-phase t (1-q))/(2*q) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [readout hn q hq h2, B_blocks, BI_blocks, Fintype.sum_sum_type]
  simp [D,phase,ite_mul,mul_ite,Matrix.diagonal_mul,G,χ]
  rw [Finset.sum_eq_single 0]
  · simp
    field_simp
    linear_combination (Complex.exp (Complex.I * (t:ℂ) * (1+q)) - Complex.exp (Complex.I * (t:ℂ) * (1-q)))*h2
  · intro b hb hne
    simp [hne]
  · simp

#print axioms rim_hub
#print axioms hub_hub
#print axioms hub_rim
#print axioms readout
#print axioms wheel_diag
end WheelSpectrum

