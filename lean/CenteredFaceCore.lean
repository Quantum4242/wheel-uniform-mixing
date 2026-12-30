import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The affine slice is centered at the target. Working in linear
subspace types avoids repeatedly transporting intrinsic interiors. -/
noncomputable section
namespace CenteredFaceCore
open Set Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem affineSpan_closure_eq (s : Set E) :
    affineSpan ℝ (closure s) = affineSpan ℝ s := by
  apply le_antisymm
  · exact affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ s)
      (affineSpan ℝ s).isClosed_of_finiteDimensional)
  · exact affineSpan_mono ℝ subset_closure

/-- No closed-hull boundary point is silently substituted for an actual
convex-hull point. Only interior points are lifted. -/
theorem interior_closure_convex_eq (C : Set E) (hC : Convex ℝ C) :
    interior (closure C) = interior C := by
  by_cases hn : (interior C).Nonempty
  · exact hC.interior_closure_eq_interior_of_nonempty_interior hn
  · have hnc : ¬ (interior (closure C)).Nonempty := by
      intro hc
      have hs := (hC.closure.interior_nonempty_iff_affineSpan_eq_top).mp hc
      rw [affineSpan_closure_eq] at hs
      exact hn ((hC.interior_nonempty_iff_affineSpan_eq_top).mpr hs)
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.not_nonempty_iff_eq_empty.mp hnc]

theorem interior_closedHull_subset_hull (S : Set E) :
    interior (closure (convexHull ℝ S)) ⊆ convexHull ℝ S := by
  rw [interior_closure_convex_eq _ (convex_convexHull ℝ S)]
  exact interior_subset

omit [FiniteDimensional ℝ E] in
theorem closedHull_eq_of_closure_eq {S Z : Set E} (h : closure S=closure Z) :
    closure (convexHull ℝ S)=closure (convexHull ℝ Z) := by
  rw [← closedConvexHull_eq_closure_convexHull, ← closedConvexHull_eq_closure_convexHull,
    ← closedConvexHull_closure_eq_closedConvexHull (𝕜 := ℝ) (s := S),
    ← closedConvexHull_closure_eq_closedConvexHull (𝕜 := ℝ) (s := Z), h]

/-- A support functional through zero exists even for lower-dimensional
convex sets. Reuse Hahn–Banach only in the full-dimensional case. -/
theorem support_at_zero (C : Set E) (hc : Convex ℝ C) (h0 : 0∈C)
    (hb : (0:E)∉interior C) :
    ∃ f : E →L[ℝ] ℝ, f≠0 ∧ ∀ x∈C, f x≤0 := by
  by_cases hn : (interior C).Nonempty
  · obtain ⟨f,hf,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hb hn
    exact ⟨f,hf,by simpa using hs⟩
  · have hp : Submodule.span ℝ C < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro he
      apply hn
      apply (hc.interior_nonempty_iff_affineSpan_eq_top).mpr
      rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ C h0),he]
      rfl
    obtain ⟨f,hf,hker⟩ := (Submodule.span ℝ C).exists_le_ker_of_lt_top hp
    refine ⟨f.toContinuousLinearMap, ?_, ?_⟩
    · exact fun h=>hf (LinearMap.toContinuousLinearMap.injective (by simpa using h))
    · intro x hx
      have hx0 : f x=0 := hker (Submodule.subset_span hx)
      simp [hx0]

omit [FiniteDimensional ℝ E] in
/-- A positive finite convex decomposition at a supporting hyperplane
uses only points on that hyperplane. -/
theorem zero_hull_cut (S : Set E) (f : E →L[ℝ] ℝ)
    (hS : ∀ x∈S, f x≤0) (h : (0:E)∈convexHull ℝ S) :
    (0:E)∈convexHull ℝ {x | x∈S ∧ f x=0} := by
  classical
  obtain ⟨I,hI,y,p,hy,hi,hp,hm,hs⟩ := eq_pos_convex_span_of_mem_convexHull h
  let _ : Fintype I := hI
  have hz : (∑ j,p j*(-f (y j)))=0 := by
    have hh := congrArg f hs
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
    simpa [mul_neg,sum_neg_distrib] using congrArg Neg.neg hh
  have hnon (j : I) : 0≤p j*(-f (y j)) :=
    mul_nonneg (hp j).le (neg_nonneg.mpr (hS _ (hy ⟨j,rfl⟩)))
  have hker (j : I) : f (y j)=0 := by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hnon j)).mp hz j (mem_univ j)
    exact neg_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (hp j).ne')
  exact mem_convexHull_of_exists_fintype p y (fun j=>(hp j).le) hm
    (fun j=>⟨hy ⟨j,rfl⟩,hker j⟩) hs

def sectionSet (S : Set E) (V : Submodule ℝ E) : Set V :=
  Subtype.val ⁻¹' S

def cut (V : Submodule ℝ E) (f : V →L[ℝ] ℝ) : Submodule ℝ E :=
  (LinearMap.ker f.toLinearMap).map V.subtype

omit [FiniteDimensional ℝ E] in
theorem cut_lt (V : Submodule ℝ E) (f : V →L[ℝ] ℝ) (hf : f≠0) :
    cut V f < V := by
  apply lt_of_le_of_ne
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := hx
    exact v.property
  · intro he
    apply hf
    ext v
    have hv : (v:E)∈cut V f := he.symm ▸ v.property
    obtain ⟨u,hu,huv⟩ := hv
    have h : u=v := Subtype.ext huv
    subst u
    exact hu

omit [FiniteDimensional ℝ E] in
/-- Transport a convex law between a centered slice and its original
linear subspace, avoiding any assumption about arithmetic coefficients. -/
theorem zero_section_iff (S : Set E) (V : Submodule ℝ E) :
    (0:V)∈convexHull ℝ (sectionSet S V) ↔
      (0:E)∈convexHull ℝ (S ∩ (V:Set E)) := by
  have he : V.subtype '' sectionSet S V = S ∩ (V:Set E) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v.property⟩
    · rintro ⟨hx,hv⟩
      exact ⟨⟨x,hv⟩,hx,rfl⟩
  rw [← he,← LinearMap.image_convexHull]
  constructor
  · intro h
    exact ⟨0,h,map_zero _⟩
  · rintro ⟨v,hv,he⟩
    have hz : v=0 := Subtype.ext (by simpa using he)
    exact hz ▸ hv

omit [FiniteDimensional ℝ E] in
theorem zero_cut_section (S : Set E) (V : Submodule ℝ E) (f : V →L[ℝ] ℝ)
    (hS : ∀ x∈sectionSet S V, f x≤0)
    (h : (0:V)∈convexHull ℝ (sectionSet S V)) :
    (0:cut V f)∈convexHull ℝ (sectionSet S (cut V f)) := by
  have hz := zero_hull_cut (sectionSet S V) f hS h
  rw [zero_section_iff]
  have he : V.subtype '' {x : V | x∈sectionSet S V ∧ f x=0}
       = S ∩ (cut V f:Set E) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv.1,⟨v,hv.2,rfl⟩⟩
    · rintro ⟨hx,⟨v,hv,rfl⟩⟩
      exact ⟨v,⟨hx,hv⟩,rfl⟩
  rw [← he,← LinearMap.image_convexHull]
  exact ⟨0,hz,map_zero _⟩

/-- Abstract finite reduction. The only interface for arithmetic admissibility
is a proper supporting functional with admissible kernel. -/
theorem exists_interior_slice (S : Set E) (Allowed : Submodule ℝ E→Prop)
    (V0 : Submodule ℝ E) (hV0 : Allowed V0)
    (h0 : (0:V0)∈convexHull ℝ (sectionSet S V0))
    (hcut : ∀ (V : Submodule ℝ E), Allowed V →
      (0:V)∈convexHull ℝ (sectionSet S V) →
      (0:V)∉interior (closure (convexHull ℝ (sectionSet S V))) →
      ∃ f : V →L[ℝ] ℝ, f≠0 ∧ (∀ x∈sectionSet S V, f x≤0) ∧ Allowed (cut V f)) :
    ∃ V : Submodule ℝ E, V≤V0 ∧ Allowed V ∧
      (0:V)∈interior (closure (convexHull ℝ (sectionSet S V))) := by
  classical
  let P : ℕ→Prop := fun r=>∃ V : Submodule ℝ E,V≤V0 ∧ Allowed V ∧
    (0:V)∈convexHull ℝ (sectionSet S V) ∧ Module.finrank ℝ V=r
  have hex : ∃ r,P r := ⟨Module.finrank ℝ V0,V0,le_rfl,hV0,h0,rfl⟩
  obtain ⟨V,hVV,hA,hmem,hr⟩ := Nat.find_spec hex
  by_cases hi : (0:V)∈interior (closure (convexHull ℝ (sectionSet S V)))
  · exact ⟨V,hVV,hA,hi⟩
  · obtain ⟨f,hf,hS,hW⟩ := hcut V hA hmem hi
    have hlt := cut_lt V f hf
    have hdim : Module.finrank ℝ (cut V f) < Nat.find hex := by
      rw [← hr]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hP : P (Module.finrank ℝ (cut V f)) :=
      ⟨cut V f,hlt.le.trans hVV,hW,zero_cut_section S V f hS hmem,rfl⟩
    exact False.elim (Nat.not_le_of_gt hdim (Nat.find_min' hex hP))

/-- Full inverse certificate from a restricted-orbit closure oracle
and an arithmetic supporting-cut interface. Neither hypothesis states
the desired convex-law conclusion. -/
theorem inverse_slice_iff (S : Set E) (Allowed : Submodule ℝ E→Prop)
    (Z : (V : Submodule ℝ E)→Set V)
    (htop : Allowed ⊤)
    (horacle : ∀ V,Allowed V → closure (sectionSet S V)=closure (Z V))
    (halgebraic : ∀ (V : Submodule ℝ E),Allowed V →
      (0:V)∈closure (convexHull ℝ (Z V)) →
      (0:V)∉interior (closure (convexHull ℝ (Z V))) →
      ∃ f : V →L[ℝ] ℝ, f≠0 ∧
        (∀ x∈closure (convexHull ℝ (Z V)), f x≤0) ∧ Allowed (cut V f)) :
    (0:E)∈convexHull ℝ S ↔ ∃ V,Allowed V ∧
      (0:V)∈interior (closure (convexHull ℝ (Z V))) := by
  constructor
  · intro h
    have h0 : (0:(⊤ : Submodule ℝ E))∈convexHull ℝ (sectionSet S ⊤) :=
      (zero_section_iff S ⊤).mpr (by simpa using h)
    have hc : ∀ (V : Submodule ℝ E), Allowed V →
        (0:V)∈convexHull ℝ (sectionSet S V) →
        (0:V)∉interior (closure (convexHull ℝ (sectionSet S V))) →
        ∃ f : V →L[ℝ] ℝ, f≠0 ∧ (∀ x∈sectionSet S V, f x≤0) ∧ Allowed (cut V f) := by
      intro V hA hm hi
      have he := closedHull_eq_of_closure_eq (horacle V hA)
      obtain ⟨f,hf,hpos,hW⟩ := halgebraic V hA (he ▸ subset_closure hm) (he ▸ hi)
      refine ⟨f,hf,?_,hW⟩
      intro x hx
      exact hpos x (he ▸ subset_closure (subset_convexHull ℝ _ hx))
    obtain ⟨V,_,hA,hi⟩ := exists_interior_slice S Allowed ⊤ htop h0 hc
    exact ⟨V,hA,closedHull_eq_of_closure_eq (horacle V hA) ▸ hi⟩
  · rintro ⟨V,hA,hi⟩
    rw [← closedHull_eq_of_closure_eq (horacle V hA)] at hi
    have hm := interior_closedHull_subset_hull (sectionSet S V) hi
    exact convexHull_mono inter_subset_left ((zero_section_iff S V).mp hm)

/-- Unrestricted version: existence of supporting cuts follows from
Hahn–Banach, including all lower-dimensional degenerate cases. -/
theorem unrestricted_inverse_iff (S : Set E)
    (Z : (V : Submodule ℝ E)→Set V)
    (horacle : ∀ V,closure (sectionSet S V)=closure (Z V)) :
    (0:E)∈convexHull ℝ S ↔ ∃ V : Submodule ℝ E,
      (0:V)∈interior (closure (convexHull ℝ (Z V))) := by
  have h := inverse_slice_iff S (fun _=>True) Z trivial (fun V _=>horacle V) (by
    intro V _ hm hi
    obtain ⟨f,hf,hs⟩ := support_at_zero _ (convex_convexHull ℝ _).closure hm hi
    exact ⟨f,hf,hs,trivial⟩)
  simpa using h

#print axioms affineSpan_closure_eq
#print axioms interior_closure_convex_eq
#print axioms interior_closedHull_subset_hull
#print axioms closedHull_eq_of_closure_eq
#print axioms support_at_zero
#print axioms zero_hull_cut
#print axioms cut_lt
#print axioms zero_section_iff
#print axioms zero_cut_section
#print axioms exists_interior_slice
#print axioms inverse_slice_iff
#print axioms unrestricted_inverse_iff
end CenteredFaceCore

