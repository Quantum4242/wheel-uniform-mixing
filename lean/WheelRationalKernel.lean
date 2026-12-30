import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace WheelRationalKernel
open scoped BigOperators
open Finset

/-- Rational flat-topped window with two tapered edges. -/
def b (l i:ℕ) : ℝ :=
  if i=0 ∨ i=l-1 then 2 else if i=1 ∨ i=l-2 then 4 else 5

theorem b_left0 (l:ℕ) : b l 0=2 := by simp [b]
theorem b_left1 {l:ℕ} (hl:5≤l) : b l 1=4 := by
  simp [b,show (1:ℕ)≠l-1 by omega]
theorem b_right0 {l:ℕ} (hl:5≤l) : b l (l-1)=2 := by simp [b]
theorem b_right1 {l:ℕ} (hl:5≤l) : b l (l-2)=4 := by
  simp [b,show l-2≠0 by omega,show l-2≠l-1 by omega]
theorem b_middle {l i:ℕ} (hi:(2:ℕ) ≤ i) (hi':i+2<l) : b l i=5 := by
  simp [b,show i≠0 by omega,show i≠1 by omega,
    show i≠l-1 by omega,show i≠l-2 by omega]

def S (l:ℕ) : ℝ := 25*l-60
def T (l:ℕ) : ℝ := S l-9
def rho (l:ℕ) : ℝ := T l/S l

theorem norm_b {l:ℕ} (hl:5≤l) : (∑ i∈range l,b l i^2)=S l := by
  have he:l=2+(l-4)+2 := by omega
  calc
    _ = (∑ i∈range 2,b l i^2)+(∑ i∈range (l-4),b l (2+i)^2)+
        ∑ i∈range 2,b l (2+(l-4)+i)^2 := by
      rw [← sum_range_add (fun i=>b l i^2) 2 (l-4),← sum_range_add (fun i=>b l i^2) (2+(l-4)) 2,← he]
    _ = S l := by
      have hm : (∑ i∈range (l-4),b l (2+i)^2)=∑ i∈range (l-4),(25:ℝ) := by
        apply sum_congr rfl
        intro i hi
        rw [b_middle (l:=l) (i:=2+i) (by omega) (by have := mem_range.mp hi; omega)]
        norm_num
      rw [hm]
      simp only [sum_range_succ,sum_range_zero,zero_add,b_left0,b_left1 hl,sum_const,card_range,nsmul_eq_mul]
      rw [show 2+(l-4)+0=l-2 by omega,show 2+(l-4)+1=l-1 by omega,b_right1 hl,b_right0 hl]
      unfold S
      rw [Nat.cast_sub (by omega : 4≤l)]
      ring

theorem adjacent_b {l:ℕ} (hl:5≤l) :
    (∑ i∈range (l-1),b l i*b l (i+1))=T l := by
  have he:l-1=2+(l-5)+2 := by omega
  calc
    _ = (∑ i∈range 2,b l i*b l (i+1))+
        (∑ i∈range (l-5),b l (2+i)*b l (2+i+1))+
        ∑ i∈range 2,b l (2+(l-5)+i)*b l (2+(l-5)+i+1) := by
      rw [← sum_range_add (fun i=>b l i*b l (i+1)) 2 (l-5),
        ← sum_range_add (fun i=>b l i*b l (i+1)) (2+(l-5)) 2,← he]
    _ = T l := by
      have hm : (∑ i∈range (l-5),b l (2+i)*b l (2+i+1))=∑ i∈range (l-5),(25:ℝ) := by
        apply sum_congr rfl
        intro i hi
        have hh:=mem_range.mp hi
        rw [b_middle (by omega : 2≤2+i) (by omega : 2+i+2<l),
          b_middle (by omega : 2≤2+i+1) (by omega : 2+i+1+2<l)]
        norm_num
      rw [hm]
      simp only [sum_range_succ,sum_range_zero,zero_add,b_left0,b_left1 hl,sum_const,card_range,nsmul_eq_mul]
      rw [show (1:ℕ)+1=2 by decide,b_middle (by omega : 2≤2) (by omega : 2+2<l)]
      rw [show 2+(l-5)+0=l-3 by omega,show 2+(l-5)+1=l-2 by omega,
        show l-3+1=l-2 by omega,show l-2+1=l-1 by omega]
      rw [b_middle (by omega : 2≤l-3) (by omega : l-3+2<l),
        b_right1 hl,b_right0 hl]
      unfold T S
      rw [Nat.cast_sub (by omega : 5≤l)]
      ring

theorem budget {s l:ℕ} (hs:12≤s) (he:s=2*l+2) :
    0<rho l ∧ rho l≤1 ∧ (s:ℝ)^2-1-2*(s-1)<((s:ℝ)^2-3)*rho l := by
  have hl:5≤l := by omega
  have hlR : (5:ℝ)≤l := by exact_mod_cast hl
  have hSR : 0<S l := by unfold S; linarith
  have hTR : 0<T l := by unfold T S; linarith
  refine ⟨div_pos hTR hSR,div_le_one_of_le₀ (by unfold T; linarith) hSR.le,?_⟩
  unfold rho
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hSR).mpr
  have hsR : (s:ℝ)=2*l+2 := by exact_mod_cast he
  rw [hsR]
  simp only [T,S]
  nlinarith [sq_nonneg ((l:ℝ)-5)]

#print axioms norm_b
#print axioms adjacent_b
#print axioms budget
end WheelRationalKernel
