import CyclePilotOverlap

/-! Finite raw counting-window convolution, with no independence of
the real generators. The L1 bound is on every finite set of real values. -/
noncomputable section
namespace CyclePilotWindow
open Finset

abbrev Law := ℝ → ℝ

def shiftSet (S : Finset ℝ) (a : ℝ) : Finset ℝ := S.image (fun x => x-a)

theorem sum_shift (S : Finset ℝ) (a : ℝ) (p : Law) :
    ∑ x ∈ shiftSet S a, p x = ∑ x ∈ S, p (x-a) := by
  unfold shiftSet
  rw [sum_image]
  intro x hx y hy h
  linarith

def boundedMass (p : Law) : Prop := ∀ S : Finset ℝ, ∑ x ∈ S, p x ≤ 1

def L1Bound (p : Law) (a B : ℝ) : Prop :=
  ∀ S : Finset ℝ, ∑ x ∈ S, |p x - p (x-a)| ≤ B

def avg (n : ℕ) (a : ℝ) (p : Law) (x : ℝ) : ℝ :=
  (∑ k ∈ range n, p (x-(k:ℝ)*a)) / n

theorem avg_nonneg (n : ℕ) (a : ℝ) (p : Law) (hp : ∀ x, 0 ≤ p x) :
    ∀ x, 0 ≤ avg n a p x := by
  intro x
  exact div_nonneg (sum_nonneg (fun k hk => hp _)) (by positivity)

theorem avg_mass (n : ℕ) (a : ℝ) (p : Law) (hn : 0 < n) (hp : boundedMass p) :
    boundedMass (avg n a p) := by
  intro S
  unfold avg
  rw [← sum_div, sum_comm, div_le_iff₀ (by exact_mod_cast hn)]
  calc
    _ ≤ ∑ k ∈ range n, (1:ℝ) := by
      apply sum_le_sum
      intro k hk
      rw [← sum_shift]
      exact hp _
    _ = _ := by simp

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, f k) - (∑ k ∈ range n, f (k+1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    linarith

/-- Exact shifted convolution difference: only two endpoint terms remain. -/
theorem avg_endpoint (n : ℕ) (a : ℝ) (p : Law) (x : ℝ) :
    avg n a p x - avg n a p (x-a) = (p x - p (x-(n:ℝ)*a)) / n := by
  unfold avg
  rw [← sub_div]
  have he (k : ℕ) : x-a-(k:ℝ)*a = x-((k+1:ℕ):ℝ)*a := by push_cast; ring
  simp_rw [he]
  have h := telescope (fun k => p (x-(k:ℝ)*a)) n
  simpa using congrArg (fun z : ℝ => z / n) h

theorem avg_own_shift (n : ℕ) (a : ℝ) (p : Law) (hn : 0 < n)
    (hp : ∀ x, 0 ≤ p x) (hm : boundedMass p) :
    L1Bound (avg n a p) a (2/(n:ℝ)) := by
  intro S
  simp_rw [avg_endpoint, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  rw [← sum_div, div_le_div_iff_of_pos_right (by exact_mod_cast hn)]
  calc
    _ ≤ ∑ x ∈ S, (p x + p (x-(n:ℝ)*a)) := by
      apply sum_le_sum
      intro x hx
      simpa [abs_of_nonneg (hp x), abs_of_nonneg (hp _)] using
        abs_sub (p x) (p (x-(n:ℝ)*a))
    _ ≤ _ := by rw [sum_add_distrib, ← sum_shift]; linarith [hm S, hm (shiftSet S ((n:ℝ)*a))]

/-- Averaging cannot enlarge a finite-set translation bound. -/
theorem avg_contract (n : ℕ) (a g B : ℝ) (p : Law) (hn : 0 < n)
    (hb : L1Bound p g B) : L1Bound (avg n a p) g B := by
  intro S
  have he (x : ℝ) : avg n a p x - avg n a p (x-g) =
      (∑ k ∈ range n, (p (x-(k:ℝ)*a)-p (x-(k:ℝ)*a-g))) / n := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib]
    simp_rw [show ∀ k : ℕ, x-g-(k:ℝ)*a = x-(k:ℝ)*a-g by intro k; ring]
  simp_rw [he, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  calc
    _ ≤ ∑ x ∈ S, (∑ k ∈ range n, |p (x-(k:ℝ)*a)-p (x-(k:ℝ)*a-g)|) / n := by
      apply sum_le_sum
      intro x hx
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact abs_sum_le_sum_abs _ _
    _ ≤ B := by
      rw [← sum_div, sum_comm, div_le_iff₀ (by exact_mod_cast hn)]
      calc
        _ ≤ ∑ k ∈ range n, B := by
          apply sum_le_sum
          intro k hk
          rw [← sum_shift S ((k:ℝ)*a) (fun x => |p x-p (x-g)|)]
          exact hb _
        _ = _ := by simp [mul_comm]

theorem L1_add (p : Law) (a b A B : ℝ)
    (ha : L1Bound p a A) (hb : L1Bound p b B) :
    L1Bound p (a+b) (A+B) := by
  intro S
  calc
    _ ≤ ∑ x ∈ S, (|p x - p (x-a)| + |p (x-a) - p (x-a-b)|) := by
      apply sum_le_sum
      intro x hx
      rw [show x-(a+b) = x-a-b by ring]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_shift S a (fun x => |p x-p (x-b)|)]
      exact add_le_add (ha S) (hb _)

theorem L1_neg (p : Law) (a B : ℝ) (ha : L1Bound p a B) : L1Bound p (-a) B := by
  intro S
  calc
    _ = ∑ x ∈ S, |p (x-(-a)) - p (x-(-a)-a)| := by
      apply sum_congr rfl
      intro x hx
      rw [show x-(-a)-a = x by ring, abs_sub_comm]
    _ ≤ B := by
      rw [← sum_shift S (-a) (fun x => |p x-p (x-a)|)]
      exact ha _

/-- Recursively normalized finite raw box law, starting at a point mass. -/
def box (n : ℕ) : List ℝ → Law
  | [] => fun x => if x = 0 then 1 else 0
  | a::A => avg n a (box n A)

theorem box_nonneg (n : ℕ) (A : List ℝ) : ∀ x, 0 ≤ box n A x := by
  induction A with
  | nil => intro x; simp [box]; split_ifs <;> norm_num
  | cons a A ih => exact avg_nonneg n a _ ih

theorem box_massBound (n : ℕ) (A : List ℝ) (hn : 0 < n) : boundedMass (box n A) := by
  induction A with
  | nil =>
    intro S
    by_cases h : 0 ∈ S <;> simp [box, h, sum_ite_eq']
  | cons a A ih => exact avg_mass n a _ hn ih

theorem box_generator (n : ℕ) (A : List ℝ) (hn : 0 < n)
    (a : ℝ) (ha : a ∈ A) : L1Bound (box n A) a (2/(n:ℝ)) := by
  induction A with
  | nil => simp at ha
  | cons b A ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact avg_own_shift n b _ hn (box_nonneg n A) (box_massBound n A hn)
    · exact avg_contract n b a _ _ hn (ih h)

/-- A signed word of raw generators costs at most its length times 2/n. -/
theorem box_word (n : ℕ) (A W : List ℝ) (hn : 0 < n)
    (hw : ∀ a ∈ W, a ∈ A ∨ -a ∈ A) :
    L1Bound (box n A) W.sum (2*(W.length:ℝ)/n) := by
  induction W with
  | nil => intro S; simp [List.sum_nil]
  | cons a W ih =>
    have hh : L1Bound (box n A) a (2/(n:ℝ)) := by
      rcases hw a (by simp) with h | h
      · exact box_generator n A hn a h
      · simpa using L1_neg _ (-a) _ (box_generator n A hn (-a) h)
    have hW := ih (fun b hb => hw b (by simp [hb]))
    have ht := L1_add _ _ _ _ _ hh hW
    simpa only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div,
      add_comm (2/(n:ℝ))] using ht

#print axioms avg_endpoint
#print axioms avg_own_shift
#print axioms avg_contract
#print axioms box_generator
#print axioms box_word
end CyclePilotWindow
