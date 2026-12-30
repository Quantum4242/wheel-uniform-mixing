import MomentCore

open scoped BigOperators
namespace ProductResonance

noncomputable section

variable {ι β γ δ : Type*} [Fintype ι] [Fintype β] [Fintype γ] [Fintype δ]

/-- A family of probability readouts has row sum one at every observation. -/
def RowNormalized (F : ι → β → β → ℝ) : Prop :=
  ∀ i x, ∑ y, F i x y = 1

def Uniform (L : Law ι) (F : ι → β → β → ℝ) : Prop :=
  ∀ x y, L.avg (fun i => F i x y) = 1 / (Fintype.card β : ℝ)

def productReadout (F : ι → β → β → ℝ) (G : ι → γ → γ → ℝ) :
    ι → (β × γ) → (β × γ) → ℝ :=
  fun i x y => F i x.1 y.1 * G i x.2 y.2

theorem productRowNormalized (F : ι → β → β → ℝ) (G : ι → γ → γ → ℝ)
    (hF : RowNormalized F) (hG : RowNormalized G) :
    RowNormalized (productReadout F G) := by
  intro i x
  unfold productReadout
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hG i x.2, mul_one]
  exact hF i x.1

theorem Law.avg_sum (L : Law ι) (f : δ → ι → ℝ) :
    L.avg (fun i => ∑ j, f j i) = ∑ j, L.avg (f j) := by
  unfold Law.avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem productUniform_left [Nonempty β] [Nonempty γ] (L : Law ι)
    (F : ι → β → β → ℝ) (G : ι → γ → γ → ℝ)
    (hn : RowNormalized G) (h : Uniform L (productReadout F G)) :
    Uniform L F := by
  classical
  intro x y
  let u : γ := Classical.choice inferInstance
  have hs : L.avg (fun i => F i x y) =
      ∑ z : γ, L.avg (fun i => F i x y * G i u z) := by
    rw [← L.avg_sum]
    congr 1
    funext i
    rw [← Finset.mul_sum, hn i u, mul_one]
  rw [hs]
  have he (z : γ) := h (x,u) (y,z)
  simp only [productReadout, Fintype.card_prod, Nat.cast_mul] at he
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hb : (Fintype.card β : ℝ) ≠ 0 := by positivity
  have hg : (Fintype.card γ : ℝ) ≠ 0 := by positivity
  field_simp

theorem productUniform_right [Nonempty β] [Nonempty γ] (L : Law ι)
    (F : ι → β → β → ℝ) (G : ι → γ → γ → ℝ)
    (hn : RowNormalized F) (h : Uniform L (productReadout F G)) :
    Uniform L G := by
  have hs : Uniform L (productReadout G F) := by
    intro x y
    have he := h (x.2,x.1) (y.2,y.1)
    simpa [productReadout, mul_comm, Fintype.card_prod] using he
  exact productUniform_left L G F hn hs

theorem productUniform_entries_factor [Nonempty β] [Nonempty γ] (L : Law ι)
    (F : ι → β → β → ℝ) (G : ι → γ → γ → ℝ)
    (hF : RowNormalized F) (hG : RowNormalized G)
    (h : Uniform L (productReadout F G)) (x y : β) (z w : γ) :
    L.avg (fun i => F i x y * G i z w) =
    L.avg (fun i => F i x y) * L.avg (fun i => G i z w) := by
  have hl := productUniform_left L F G hG h x y
  have hr := productUniform_right L F G hF h z w
  have hp := h (x,z) (y,w)
  simp only [productReadout, Fintype.card_prod, Nat.cast_mul] at hp
  rw [hl,hr,hp]
  ring

/-- An affine readout of all matrix entries. -/
def affineReadout (F : ι → β → β → ℝ) (c : ℝ) (u : β × β → ℝ) : ι → ℝ :=
  fun i => c + ∑ jk, u jk * F i jk.1 jk.2

theorem avg_affineReadout (L : Law ι) (F : ι → β → β → ℝ) (c : ℝ) (u : β × β → ℝ) :
    L.avg (affineReadout F c u) =
    c + ∑ jk, u jk * L.avg (fun i => F i jk.1 jk.2) := by
  unfold affineReadout
  rw [L.avg_add, L.avg_const, L.avg_sum]
  simp_rw [L.avg_smul]

/-- Joint uniformity implies factorized expectation of every pair of affine readouts,
not merely matrix entries. This is the reusable moment bridge. -/
theorem productUniform_affine_factor [Nonempty β] [Nonempty γ] (L : Law ι)
    (F : ι → β → β → ℝ) (G : ι → γ → γ → ℝ)
    (hF : RowNormalized F) (hG : RowNormalized G)
    (h : Uniform L (productReadout F G))
    (c d : ℝ) (u : β × β → ℝ) (v : γ × γ → ℝ) :
    L.avg (fun i => affineReadout F c u i * affineReadout G d v i) =
    L.avg (affineReadout F c u) * L.avg (affineReadout G d v) := by
  classical
  let f : β × β → ι → ℝ := fun jk i => u jk * F i jk.1 jk.2
  let g : γ × γ → ι → ℝ := fun jk i => v jk * G i jk.1 jk.2
  have hfg (j : β × β) (k : γ × γ) :
      L.avg (fun i => f j i * g k i) = L.avg (f j) * L.avg (g k) := by
    unfold f g
    have he : (fun i => u j * F i j.1 j.2 * (v k * G i k.1 k.2)) =
        fun i => (u j * v k) * (F i j.1 j.2 * G i k.1 k.2) := by
      funext i; ring
    rw [he, L.avg_smul, L.avg_smul, L.avg_smul,
      productUniform_entries_factor L F G hF hG h]
    ring
  have hs (j : β × β) :
      L.avg (fun i => f j i * affineReadout G d v i) =
      L.avg (f j) * L.avg (affineReadout G d v) := by
    change L.avg (fun i => f j i * (d + ∑ k, g k i)) =
      L.avg (f j) * L.avg (fun i => d + ∑ k, g k i)
    have he : (fun i => f j i * (d + ∑ k, g k i)) =
        fun i => d * f j i + ∑ k, f j i * g k i := by
      funext i
      rw [mul_add, Finset.mul_sum, mul_comm (f j i) d]
    rw [he, L.avg_add, L.avg_smul, L.avg_sum, L.avg_add, L.avg_const, L.avg_sum]
    simp_rw [hfg]
    rw [mul_add, Finset.mul_sum]
    ring
  change L.avg (fun i => (c + ∑ j, f j i) * affineReadout G d v i) =
      L.avg (fun i => c + ∑ j, f j i) * L.avg (affineReadout G d v)
  have he : (fun i => (c + ∑ j, f j i) * affineReadout G d v i) =
      fun i => c * affineReadout G d v i + ∑ j, f j i * affineReadout G d v i := by
    funext i
    rw [add_mul, Finset.sum_mul]
  rw [he, L.avg_add, L.avg_smul, L.avg_sum, L.avg_add, L.avg_const, L.avg_sum]
  simp_rw [hs]
  rw [add_mul, Finset.sum_mul]

end
end ProductResonance

#print axioms ProductResonance.productUniform_left
#print axioms ProductResonance.productUniform_right
#print axioms ProductResonance.productUniform_affine_factor


