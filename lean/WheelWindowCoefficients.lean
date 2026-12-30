import WheelRationalKernel

noncomputable section
namespace WheelWindowCoefficients
open scoped BigOperators
open Finset WheelRationalKernel

/-- Duplicate every window digit. -/
def a (l i:ℕ) : ℝ := b l (i/2)

theorem sum_pairs {A:Type*} [AddCommMonoid A] (f:ℕ→A) (l:ℕ) :
    ∑ i∈range (2*l),f i = ∑ j∈range l,(f (2*j)+f (2*j+1)) := by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [Nat.mul_succ,show 2*l+2=2*l+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    abel

theorem a_even (l j:ℕ) : a l (2*j)=b l j := by
  unfold a
  congr 1
  omega

theorem a_odd (l j:ℕ) : a l (2*j+1)=b l j := by
  unfold a
  congr 1
  omega

theorem a_norm {l:ℕ} (hl:5≤l) :
    (∑ i∈range (2*l),a l i*a l i)=2*S l := by
  rw [sum_pairs]
  simp_rw [a_even,a_odd,← two_mul,← mul_sum,← pow_two,norm_b hl]

theorem a_adjacent {l:ℕ} (hl:5≤l) :
    (∑ i∈range (2*l-1),a l i*a l (i+1))=S l+T l := by
  have he:2*l-1=2*(l-1)+1 := by omega
  rw [he,sum_range_succ,sum_pairs]
  have he' (j:ℕ) : 2*j+1+1=2*(j+1) := by omega
  simp_rw [he',a_even,a_odd,sum_add_distrib]
  have hn : (∑ j∈range (l-1),b l j*b l j)+b l (l-1)*b l (l-1)=S l := by
    rw [← sum_range_succ,show l-1+1=l by omega]
    simpa [pow_two] using norm_b hl
  -- The middle sum is the length-l-1 adjacent B sum.
  rw [adjacent_b hl]
  linarith

theorem a_distance_two {l:ℕ} (hl:5≤l) :
    (∑ i∈range (2*l-2),a l i*a l (i+2))=2*T l := by
  rw [show 2*l-2=2*(l-1) by omega,sum_pairs]
  have he (j:ℕ) : 2*j+2=2*(j+1) := by omega
  have he' (j:ℕ) : 2*j+1+2=2*(j+1)+1 := by omega
  simp_rw [he,he',a_even,a_odd,← two_mul,← mul_sum,adjacent_b hl]

/-- The Laurent coefficient at nonnegative integer displacement k is
an ordinary truncated autocorrelation, with no modular wraparound. -/
theorem coeff_shift {L k:ℕ} (h:k≤L) (f:ℕ→ℝ) :
    (∑ p:Fin L,∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)+(k:ℤ)=0 then f p.val*f q.val else 0)=
    ∑ p∈range (L-k),f p*f (p+k) := by
  classical
  have he (p:Fin L) : (∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)+(k:ℤ)=0 then f p.val*f q.val else 0)=
      if p.val+k<L then f p.val*f (p.val+k) else 0 := by
    split_ifs with hp
    · let q:Fin L:=⟨p.val+k,hp⟩
      rw [sum_eq_single q]
      · simp [q]
      · intro i _ hi
        have hne:(p.val:ℤ)-(i.val:ℤ)+(k:ℤ)≠0 := by
          intro he'
          apply hi
          exact Fin.ext (by dsimp [q]; omega)
        simp [hne]
      · simp
    · apply sum_eq_zero
      intro q _
      have hne:(p.val:ℤ)-(q.val:ℤ)+(k:ℤ)≠0 := by have := q.isLt; omega
      simp [hne]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun p:ℕ=>if p+k<L then f p*f (p+k) else 0) L]
  rw [← sum_filter]
  apply sum_congr
  · ext p
    simp only [mem_filter,mem_range]
    omega
  · intro p _
    rfl

theorem coeff_neg {L:ℕ} (f:Fin L→ℝ) (k:ℤ) :
    (∑ p:Fin L,∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)-k=0 then f p*f q else 0)=
    ∑ p:Fin L,∑ q:Fin L,if (p.val:ℤ)-(q.val:ℤ)+k=0 then f p*f q else 0 := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  have he : (q.val:ℤ)-(p.val:ℤ)-k=0 ↔ (p.val:ℤ)-(q.val:ℤ)+k=0 := by omega
  simp [he,mul_comm]

#print axioms a_norm
#print axioms a_adjacent
#print axioms a_distance_two
#print axioms coeff_shift
#print axioms coeff_neg
end WheelWindowCoefficients
