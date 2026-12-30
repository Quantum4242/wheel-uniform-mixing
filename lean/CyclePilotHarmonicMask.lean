import CyclePilotGeneralReadout

/-! The generic harmonic-mask induction used in CRT label constructions.
No cyclotomic, graph, or spectral assumptions enter this module. -/
noncomputable section
namespace CyclePilotHarmonicMask
open Finset
variable {K : Type*} [Field K]

/-- A length >= 2 nonzero list of any prescribed sum over a field
with an element other than 0 and 1. -/
theorem nonzeroSum (h : ℕ) (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (s : K) :
    ∃ f : Fin (h+2) → K, (∀ i, f i ≠ 0) ∧ ∑ i, f i = s := by
  classical
  induction h generalizing s with
  | zero =>
    let x := if s = 1 then a else 1
    have hx : x ≠ 0 := by dsimp [x]; split_ifs <;> simp [ha0]
    have hy : s-x ≠ 0 := by
      dsimp [x]
      split_ifs with hs
      · rw [hs]; exact sub_ne_zero.mpr (Ne.symm ha1)
      · exact sub_ne_zero.mpr hs
    refine ⟨Fin.cons x (fun _ => s-x), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hy
    · rw [Fin.sum_univ_succ]
      simp
  | succ h ih =>
    obtain ⟨g, hg, hsum⟩ := ih (s-1)
    refine ⟨Fin.cons 1 g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hg j
    · rw [Fin.sum_univ_succ]
      simp [hsum]

abbrev Axis (h : ℕ) := Option (Bool × Fin h)

/-- A new highest nonzero coordinate determines orientation,
with the old orientation retained at the singleton zero. -/
def orient {X : Type*} {h : ℕ} (o : X → Bool) (x : X) : Axis h → Bool
  | none => o x
  | some (b, _) => b

def plus {X : Type*} {h : ℕ} (A B : X → K) (c d : Fin h → K)
    (x : X) : Axis h → K
  | none => A x
  | some (true, i) => c i * A x + d i * B x
  | some (false, _) => 0

def minus {X : Type*} {h : ℕ} (A B : X → K) (c d : Fin h → K)
    (x : X) : Axis h → K
  | none => B x
  | some (true, _) => 0
  | some (false, i) => d i * A x + c i * B x

/-- New-axis harmonicity from the two chosen coefficient sums. -/
theorem newAxis {X : Type*} {h : ℕ} (A B : X → K) (c d : Fin h → K)
    (hc : ∑ i, c i = -1) (hd : ∑ i, d i = 0) (x : X) :
    (∑ b : Axis h, plus A B c d x b) = 0 ∧
    (∑ b : Axis h, minus A B c d x b) = 0 := by
  simp [Fintype.sum_option, Fintype.sum_prod_type,
    plus, minus, sum_add_distrib, ← sum_mul, hc, hd]

/-- Each old fiber remains harmonic at every fixed new coordinate.
Apply separately to each old axis (arbitrary finite fiber type). -/
theorem oldAxis {X I : Type*} [Fintype I] {h : ℕ}
    (A B : X → K) (c d : Fin h → K) (φ : I → X)
    (hA : ∑ i, A (φ i) = 0) (hB : ∑ i, B (φ i) = 0) (b : Axis h) :
    (∑ i, plus A B c d (φ i) b) = 0 ∧
    (∑ i, minus A B c d (φ i) b) = 0 := by
  rcases b with _ | ⟨b,i⟩
  · exact ⟨hA,hB⟩
  · cases b <;> simp [plus, minus, sum_add_distrib, ← mul_sum, hA, hB]

/-- Supports are exactly the two new orientation classes,
so they partition the domain with no cancellation on support. -/
theorem support {X : Type*} {h : ℕ} (o : X → Bool)
    (A B : X → K) (c d : Fin h → K)
    (hA : ∀ x, A x ≠ 0 ↔ o x = true)
    (hB : ∀ x, B x ≠ 0 ↔ o x = false)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (x : X) (b : Axis h) :
    (plus A B c d x b ≠ 0 ↔ orient o x b = true) ∧
    (minus A B c d x b ≠ 0 ↔ orient o x b = false) := by
  rcases b with _ | ⟨b,i⟩
  · exact ⟨hA x,hB x⟩
  · cases ho : o x
    · have ha : A x = 0 := by simpa [ho] using hA x
      have hb : B x ≠ 0 := (hB x).2 ho
      cases b <;> simp [plus, minus, orient, ha, hb, hc i, hd i]
    · have ha : A x ≠ 0 := (hA x).2 ho
      have hb : B x = 0 := by simpa [ho] using hB x
      cases b <;> simp [plus, minus, orient, ha, hb, hc i, hd i]

theorem zeroPlus {X : Type*} {h : ℕ} (A B : X → K) (c d : Fin h → K)
    (x : X) (hx : A x = 1) : plus A B c d x none = 1 := hx

/-- The coefficient choice and both harmonicity directions can be invoked
as one recursion step. Every previous fiber can be supplied separately,
including fibers of different types; no common type of old axes is needed. -/
theorem step {X : Type*} (h : ℕ) (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (o : X → Bool) (A B : X → K)
    (hA : ∀ x, A x ≠ 0 ↔ o x = true)
    (hB : ∀ x, B x ≠ 0 ↔ o x = false) :
    ∃ c d : Fin (h+2) → K, (∑ i, c i = -1) ∧ (∑ i, d i = 0) ∧
      (∀ i, c i ≠ 0) ∧ (∀ i, d i ≠ 0) ∧
      (∀ x, (∑ b : Axis (h+2), plus A B c d x b) = 0 ∧
        (∑ b : Axis (h+2), minus A B c d x b) = 0) ∧
      (∀ x b, (plus A B c d x b ≠ 0 ↔ orient o x b = true) ∧
        (minus A B c d x b ≠ 0 ↔ orient o x b = false)) := by
  obtain ⟨c, hc, hcs⟩ := nonzeroSum h a ha0 ha1 (-1)
  obtain ⟨d, hd, hds⟩ := nonzeroSum h a ha0 ha1 0
  exact ⟨c,d,hcs,hds,hc,hd,newAxis A B c d hcs hds,
    support o A B c d hA hB hc hd⟩

#print axioms step
#print axioms nonzeroSum
#print axioms newAxis
#print axioms oldAxis
#print axioms support
#print axioms zeroPlus
end CyclePilotHarmonicMask
