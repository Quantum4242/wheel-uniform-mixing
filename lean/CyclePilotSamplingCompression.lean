import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin

open Finset Affine
open scoped BigOperators

namespace CyclePilotSamplingCompression

/-- Finite indexed probability laws can be compressed without introducing new points,
retaining every observable and giving strictly positive weights on distinct selected points.
The classical Carathéodory dimension bound is used, not any approximation. -/
theorem compress_indexed {I X D : Type*} [Fintype I] [Fintype D]
    (t : I → X) (p : I → ℝ) (f : X → D → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ S : Finset X, ∃ q : X → ℝ,
      S.Nonempty ∧ S.card ≤ Fintype.card D + 1 ∧
      (∀ x ∈ S, x ∈ Set.range t) ∧ (∀ x ∈ S, 0 < q x) ∧
      ∑ x ∈ S, q x = 1 ∧
      ∀ d, ∑ x ∈ S, q x * f x d = ∑ i, p i * f (t i) d := by
  classical
  let y : D → ℝ := ∑ i, p i • f (t i)
  let R : Set (D → ℝ) := Set.range (f ∘ t)
  have hy : y ∈ convexHull ℝ R :=
    mem_convexHull_of_exists_fintype p (f ∘ t) hp hs
      (fun i => ⟨i, rfl⟩) rfl
  obtain ⟨J, hJ, z, w, hz, hi, hw, hsum, hzsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let : Fintype J := hJ
  have hdim : Fintype.card J ≤ Fintype.card D + 1 := by
    calc
      Fintype.card J ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        hi.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (D → ℝ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = Fintype.card D + 1 := by rw [Module.finrank_pi]
  have hpre (j : J) : ∃ i, f (t i) = z j :=
    hz ⟨j, rfl⟩
  choose i hi' using hpre
  let u : J → X := t ∘ i
  have hu (j : J) : f (u j) = z j := hi' j
  have hinj : Function.Injective u := by
    intro a b hab
    apply hi.injective
    rw [← hu, ← hu, hab]
  let S : Finset X := univ.image u
  let q : X → ℝ := fun x => if h : ∃ j, u j = x then w (Classical.choose h) else 0
  have hq (j : J) : q (u j) = w j := by
    let h : ∃ k, u k = u j := ⟨j, rfl⟩
    simp only [q, dite_eq_left h]
    congr 1
    exact hinj (Classical.choose_spec h)
  have hSsum : ∑ x ∈ S, q x = 1 := by
    dsimp only [S]
    rw [sum_image (fun a _ b _ h => hinj h)]
    simpa only [hq] using hsum
  have hSnonempty : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hSsum
    simp at hSsum
  refine ⟨S, q, hSnonempty, ?_, ?_, ?_, hSsum, ?_⟩
  · dsimp only [S]
    rw [card_image_of_injective _ hinj, card_univ]
    exact hdim
  · intro x hx
    rcases mem_image.mp hx with ⟨j, _, rfl⟩
    exact ⟨i j, rfl⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨j, _, rfl⟩
    rw [hq]
    exact hw j
  · intro d
    dsimp only [S]
    rw [sum_image (fun a _ b _ h => hinj h)]
    simp only [hq, hu]
    have hc := congrFun hzsum d
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y] using hc

/-- Exact transfer from the list interface. Repetition in the original list is legal:
weights are counted once per original occurrence, but the new support is a finset. -/
theorem compress_list {D : Type*} [Fintype D]
    (T : List ℝ) (p : ℝ → ℝ) (f : ℝ → D → ℝ)
    (hp : ∀ t ∈ T, 0 ≤ p t) (ht : ∀ t ∈ T, 0 < t)
    (hs : (T.map p).sum = 1) :
    ∃ S : Finset ℝ, ∃ q : ℝ → ℝ,
      S.Nonempty ∧ S.card ≤ Fintype.card D + 1 ∧
      (∀ t ∈ S, t ∈ T ∧ 0 < t ∧ 0 < q t) ∧
      ∑ t ∈ S, q t = 1 ∧
      ∀ d, ∑ t ∈ S, q t * f t d = (T.map (fun t => p t * f t d)).sum := by
  classical
  let t : Fin T.length → ℝ := fun i => T[i.val]
  have hmem (i : Fin T.length) : t i ∈ T := List.get_mem T i
  have hmap (g : ℝ → ℝ) : List.ofFn (fun i => g (t i)) = T.map g := by
    simpa only [List.map_ofFn, t, Function.comp_def] using
      congrArg (List.map g) (List.ofFn_getElem (xs := T))
  have hsum (g : ℝ → ℝ) : ∑ i, g (t i) = (T.map g).sum := by
    rw [← hmap g, List.sum_ofFn]
  obtain ⟨S, q, hn, hc, hsub, hpos, hq, he⟩ :=
    compress_indexed t (p ∘ t) f (fun i => hp _ (hmem i))
      (by simpa only [Function.comp_apply, hsum] using hs)
  refine ⟨S, q, hn, hc, ?_, hq, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := hsub x hx
    exact ⟨hmem i, ht _ (hmem i), hpos _ hx⟩
  · intro d
    rw [he d]
    exact hsum (fun x => p x * f x d)

end CyclePilotSamplingCompression

#print axioms CyclePilotSamplingCompression.compress_indexed
#print axioms CyclePilotSamplingCompression.compress_list
