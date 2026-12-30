import CyclePilotFullRoot

/-! Real root-pair relations whenever the cyclic order has an odd prime
divisor. The half-fibre identity replaces the integer projection and
does not divide by two in the label group. -/

open scoped BigOperators
namespace CyclePilotProjection
open Finset
variable {N : ℕ} [NeZero N]

def reversal (v : ZMod N → ℤ) : ZMod N → ℤ := fun j => v (-j)

theorem fourier_reversal (v : ZMod N → ℤ) (k : ZMod N) :
    fourier (reversal v) k = fourier v (-k) := by
  let e : ZMod N ≃ ZMod N := Equiv.neg _
  unfold fourier reversal
  calc
    (∑ j, (v (-j) : ℂ) * chi (k*j)) =
        ∑ j, (v (-e j) : ℂ) * chi (k*e j) := (e.sum_comp _).symm
    _ = _ := by simp [e, mul_neg, neg_mul]

theorem fourier_add (v w : ZMod N → ℤ) (k : ZMod N) :
    fourier (v+w) k = fourier v k + fourier w k := by
  simp [fourier, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem real_root_word (v : ZMod N → ℤ)
    (hv : ∑ j, (v j : ℂ) * (chi j + chi (-j)) = 0) :
    fourier (v + reversal v) 1 = 0 := by
  rw [fourier_add, fourier_reversal]
  simpa [fourier, mul_add, Finset.sum_add_distrib] using hv

theorem pair_add {A : Type*} [AddCommGroup A] (v w : ZMod N → ℤ) (f : ZMod N → A) :
    pair (v+w) f = pair v f + pair w f := by
  simp [pair, add_smul, Finset.sum_add_distrib]

theorem pair_reversal {A : Type*} [AddCommGroup A] (v : ZMod N → ℤ) (f : ZMod N → A) :
    pair (reversal v) f = ∑ j, v j • f (-j) := by
  let e : ZMod N ≃ ZMod N := Equiv.neg _
  unfold pair reversal
  calc
    (∑ j, v (-j) • f j) = ∑ j, v (-e j) • f (e j) := (e.sum_comp _).symm
    _ = _ := by simp [e]

/-- The exact additive sum over an odd cyclic fibre splits into the central
label and symmetric nonzero pairs. No scalar division in A. -/
theorem odd_fibre_centered {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (h : ℕ) (b j : G) (f : G → A) (hb : (2*h+1) • b = 0) :
    ∑ l : Fin (2*h+1), f (j+(l:ℕ) • b) =
      f j + ∑ l ∈ range h, (f (j+(l+1) • b) + f (j-(l+1) • b)) := by
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => f (j+l • b)) (2*h+1),
    sum_range_succ']
  simp only [zero_nsmul, add_zero]
  rw [show 2*h = h+h by omega, sum_range_add]
  have hr : ∑ l ∈ range h, f (j+(h+l+1) • b) =
      ∑ l ∈ range h, f (j-(l+1) • b) := by
    rw [← sum_range_reflect (fun l : ℕ => f (j+(h+l+1) • b)) h]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := mem_range.mp hl
    have he : (h + (h-1-l) + 1) + (l+1) = 2*h+1 := by omega
    have hz : (h+(h-1-l)+1) • b + (l+1) • b = 0 := by rw [← add_nsmul, he, hb]
    have hh : (h+(h-1-l)+1) • b = -((l+1) • b) := eq_neg_of_add_eq_zero_left hz
    rw [hh, sub_eq_add_neg]
  rw [hr, sum_add_distrib]
  abel

/-- A true real eigenvalue relation on any cyclic order with an odd prime
divisor preserves every reflection-symmetric prime-fibre-zero label,
including target groups with 2-torsion and even cyclic orders. -/
theorem real_relation_with_odd_prime {A : Type*} [AddCommGroup A]
    (hN : 1 < N) (h : ℕ) (hp : Nat.Prime (2*h+1)) (hd : 2*h+1 ∣ N)
    (v : ZMod N → ℤ) (f : ZMod N → A)
    (hv : ∑ j, (v j : ℂ) * CyclePilotFourier.eigenvalue j = 0)
    (hs : ∀ j, f (-j)=f j)
    (hf : ∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ j,
      ∑ l : Fin p, f (j+(l:ℕ) • ((N/p:ℕ):ZMod N)) = 0) :
    pair v f = 0 := by
  let b : ZMod N := ((N/(2*h+1):ℕ):ZMod N)
  have hb : (2*h+1) • b = 0 := by
    simp only [b, nsmul_eq_mul, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      (by rw [Nat.mul_div_cancel' hd])
  have hroot := real_root_word v hv
  have hpair (l : ℕ) :
      ∑ j, v j • (f (j+l • b) + f (j-l • b)) = 0 := by
    have hz : fourier (shift (l • b) (v+reversal v)) 1 = 0 := by
      rw [fourier_shift, hroot, mul_zero]
    have hh := full_root_relation_preserved hN (shift (l • b) (v+reversal v)) f
      (by simpa [fourier] using hz) hf
    change pair (shift (l • b) (v+reversal v)) f = 0 at hh
    rw [shift_pair] at hh
    change ∑ j, (v j + reversal v j) • f (j+l • b) = 0 at hh
    simp_rw [add_smul, Finset.sum_add_distrib] at hh
    change (∑ j, v j • f (j+l • b)) +
      pair (reversal v) (fun j => f (j+l • b)) = 0 at hh
    rw [pair_reversal] at hh
    have hsym (j : ZMod N) : f (-j+l • b)=f (j-l • b) := by
      rw [← hs (-j+l • b)]
      congr 1
      abel
    simpa only [smul_add, sum_add_distrib, hsym] using hh
  have hcenter (j : ZMod N) :
      f j + ∑ l ∈ range h, (f (j+(l+1) • b) + f (j-(l+1) • b)) = 0 := by
    rw [← odd_fibre_centered h b j f hb]
    exact hf (2*h+1) hp hd j
  have hh : ∑ j, v j •
      (f j + ∑ l ∈ range h, (f (j+(l+1) • b) + f (j-(l+1) • b))) = 0 := by
    simp_rw [hcenter, smul_zero]
    simp
  simp_rw [smul_add, smul_sum, sum_add_distrib] at hh
  rw [Finset.sum_comm] at hh
  simp_rw [hpair] at hh
  simpa [pair] using hh

#print axioms fourier_reversal
#print axioms fourier_add
#print axioms real_root_word
#print axioms pair_add
#print axioms pair_reversal
#print axioms odd_fibre_centered
#print axioms real_relation_with_odd_prime

end CyclePilotProjection

