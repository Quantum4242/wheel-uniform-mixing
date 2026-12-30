import CyclePilotWindow

/-! Explicit finite support, mass one, and square-root overlap of the
normalized raw box, including collisions among real words. -/
noncomputable section
namespace CyclePilotWindowMass
open Finset CyclePilotWindow

def boxSupport (n : ℕ) : List ℝ → Finset ℝ
  | [] => {0}
  | a::A => (range n).biUnion (fun k => (boxSupport n A).image (fun x => x+(k:ℝ)*a))

theorem box_outside (n : ℕ) (A : List ℝ) (x : ℝ) (hx : x ∉ boxSupport n A) :
    box n A x = 0 := by
  induction A generalizing x with
  | nil => simp [boxSupport] at hx; simp [box, hx]
  | cons a A ih =>
    change avg n a (box n A) x = 0
    unfold avg
    have hz : ∑ k ∈ range n, box n A (x-(k:ℝ)*a) = 0 := by
      apply sum_eq_zero
      intro k hk
      apply ih
      intro hm
      apply hx
      exact mem_biUnion.mpr ⟨k,hk,mem_image.mpr ⟨x-(k:ℝ)*a,hm,by ring⟩⟩
    rw [hz, zero_div]

theorem box_mass (n : ℕ) (A : List ℝ) (hn : 0 < n) (S : Finset ℝ)
    (hS : boxSupport n A ⊆ S) : ∑ x ∈ S, box n A x = 1 := by
  induction A generalizing S with
  | nil =>
    have h : (0:ℝ) ∈ S := hS (by simp [boxSupport])
    simp [box, h, sum_ite_eq']
  | cons a A ih =>
    change ∑ x ∈ S, avg n a (box n A) x = 1
    unfold avg
    rw [← sum_div, sum_comm]
    have h (k : ℕ) (hk : k ∈ range n) :
        ∑ x ∈ S, box n A (x-(k:ℝ)*a) = 1 := by
      rw [← sum_shift]
      apply ih
      intro x hx
      apply mem_image.mpr
      refine ⟨x+(k:ℝ)*a, ?_, by ring⟩
      apply hS
      exact mem_biUnion.mpr ⟨k,hk,mem_image.mpr ⟨x,hx,rfl⟩⟩
    rw [sum_congr rfl h]
    simp [ne_of_gt hn]

def boxCount (n : ℕ) : List ℝ → ℝ → ℕ
  | [] => fun x => if x = 0 then 1 else 0
  | a::A => fun x => ∑ k ∈ range n, boxCount n A (x-(k:ℝ)*a)

theorem box_eq_count (n : ℕ) (A : List ℝ) (x : ℝ) :
    box n A x = (boxCount n A x : ℝ) / (n:ℝ)^A.length := by
  induction A generalizing x with
  | nil => by_cases h : x = 0 <;> simp [box, boxCount, h]
  | cons a A ih =>
    change avg n a (box n A) x =
      (↑(∑ k ∈ range n, boxCount n A (x-(k:ℝ)*a)) : ℝ) / (n:ℝ)^(A.length+1)
    unfold avg
    simp_rw [ih]
    rw [← sum_div, div_div, pow_succ]
    push_cast
    rfl

def overlapSupport (n : ℕ) (A : List ℝ) (w : ℝ) : Finset ℝ :=
  boxSupport n A ∪ (boxSupport n A).image (fun x => x+w)

def overlap (n : ℕ) (A : List ℝ) (w : ℝ) : ℝ :=
  ∑ x ∈ overlapSupport n A w, Real.sqrt (box n A x) * Real.sqrt (box n A (x-w))

/-- Exact TV-to-overlap attenuation bound for any finite signed word.
No generator independence or finite label consistency is assumed here. -/
theorem box_overlap (n : ℕ) (A W : List ℝ) (hn : 0 < n)
    (hw : ∀ a ∈ W, a ∈ A ∨ -a ∈ A) :
    0 ≤ 1 - overlap n A W.sum ∧
      1 - overlap n A W.sum ≤ (W.length:ℝ)/n := by
  let S := overlapSupport n A W.sum
  have hm : ∑ x ∈ S, box n A x = 1 :=
    box_mass n A hn S (fun x hx => mem_union_left _ hx)
  have hm' : ∑ x ∈ S, box n A (x-W.sum) = 1 := by
    rw [← sum_shift]
    apply box_mass n A hn
    intro x hx
    apply mem_image.mpr
    refine ⟨x+W.sum, mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩), by ring⟩
  have hl := box_word n A W hn hw S
  have ho := CyclePilotOverlap.overlap_bounds S (box n A) (fun x => box n A (x-W.sum))
    (fun x _ => box_nonneg n A x) (fun x _ => box_nonneg n A (x-W.sum)) hm hm'
  change 0 ≤ 1 - (∑ x ∈ S, Real.sqrt (box n A x) * Real.sqrt (box n A (x-W.sum))) ∧
      1 - (∑ x ∈ S, Real.sqrt (box n A x) * Real.sqrt (box n A (x-W.sum))) ≤ (W.length:ℝ)/n
  constructor
  · linarith [ho.2]
  · rw [mul_div_assoc] at hl
    linarith [ho.1]

#print axioms box_mass
#print axioms box_eq_count
#print axioms box_overlap
end CyclePilotWindowMass
