import WheelWindowCoefficients

noncomputable section
namespace WheelTentKernel
open scoped BigOperators
open Finset WheelWindowCoefficients
set_option maxHeartbeats 1000000

def a (l i:ℕ) : ℝ := if i<l then (i:ℝ)+1 else 2*(l:ℝ)-i
def S (l:ℕ) : ℝ := (l:ℝ)*(l+1)*(2*l+1)/3
def loss (l k:ℕ) : ℝ := if k=0 then 0 else if k=1 then l else if k=2 then 4*(l:ℝ)-2 else 9*(l:ℝ)-9

private theorem left (l i:ℕ) (h:i<l) : a l i=(i:ℝ)+1 := by simp [a,h]
private theorem right_val (l i:ℕ) (h : l ≤ i) : a l i=2*(l:ℝ)-i := by simp [a,Nat.not_lt.mpr h]

theorem ramp_sum (t k:ℕ) :
    ∑ i∈range t,((i:ℝ)+1)*((i:ℝ)+k+1) =
      (t:ℝ)*(t+1)*(2*t+1+3*k)/6 := by
  induction t with
  | zero=>simp
  | succ t ih=>rw [sum_range_succ,ih]; push_cast; ring

/-- An exact rational tent window: the autocorrelation splits into
two identical ramps and just k crossing terms. -/
theorem autocorr_blocks (l k:ℕ) (hk:k≤l) :
    ∑ i∈range (2*l-k),a l i*a l (i+k) =
      2*(∑ i∈range (l-k),((i:ℝ)+1)*((i:ℝ)+k+1))+
      ∑ i∈range k,(((l-k:ℕ):ℝ)+i+1)*((l:ℝ)-i) := by
  have hlen: 2*l-k=(l-k)+k+(l-k) := by omega
  conv_lhs => rw [hlen, sum_range_add, sum_range_add]
  have hfirst : (∑ i∈range (l-k),a l i*a l (i+k))=
      ∑ i∈range (l-k),((i:ℝ)+1)*((i:ℝ)+k+1) := by
    apply sum_congr rfl
    intro i hi
    have hh:=mem_range.mp hi
    rw [left _ _ (by omega),left _ _ (by omega)]
    push_cast
    ring
  have hmid : (∑ i∈range k,a l ((l-k)+i)*a l ((l-k)+i+k))=
      ∑ i∈range k,(((l-k:ℕ):ℝ)+i+1)*((l:ℝ)-i) := by
    apply sum_congr rfl
    intro i hi
    have hh:=mem_range.mp hi
    rw [left _ _ (by omega),right_val _ _ (by omega)]
    push_cast
    rw [Nat.cast_sub hk]
    ring
  have hlast : (∑ i∈range (l-k),a l ((l-k)+k+i)*a l ((l-k)+k+i+k))=
      ∑ i∈range (l-k),((i:ℝ)+1)*((i:ℝ)+k+1) := by
    rw [← sum_range_reflect (fun i:ℕ=>((i:ℝ)+1)*((i:ℝ)+k+1)) (l-k)]
    apply sum_congr rfl
    intro i hi
    have hh:=mem_range.mp hi
    rw [right_val _ _ (by omega),right_val _ _ (by omega)]
    rw [Nat.cast_sub (by omega : i≤l-k-1),Nat.cast_sub (by omega : 1≤l-k)]
    push_cast
    rw [Nat.cast_sub hk]
    ring
  rw [hfirst,hmid,hlast]
  ring

theorem autocorr (l k:ℕ) (hl:3≤l) (hk:k≤3) :
    ∑ i∈range (2*l-k),a l i*a l (i+k) = S l-loss l k := by
  rw [autocorr_blocks l k (by omega),ramp_sum]
  interval_cases k <;> simp only [loss,if_pos rfl,if_neg (by decide: (1:ℕ)≠0),if_neg (by decide: (2:ℕ)≠0),if_neg (by decide: (2:ℕ)≠1),if_neg (by decide: (3:ℕ)≠0),if_neg (by decide: (3:ℕ)≠1),if_neg (by decide: (3:ℕ)≠2),S]
  all_goals
    norm_num [Finset.sum_range_succ]
    push_cast [Nat.cast_sub (by omega : 1≤l),Nat.cast_sub (by omega : 2≤l),Nat.cast_sub (by omega : 3≤l)]
    <;> ring

#print axioms autocorr
end WheelTentKernel
