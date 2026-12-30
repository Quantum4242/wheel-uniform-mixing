import CyclePilotFourierSquare

/-! Character-weighted finite cosine square and finite raw-word labels.
Equal real frequencies require equal labels by an explicit soundness
premise, not a lattice/quotient construction. -/
noncomputable section
namespace CyclePilotCharacterWindow
open Finset CyclePilotCosineAlgebra CyclePilotCorrection CyclePilotFourierSquare

variable {G : Type*} [AddCommGroup G]

def ch (χ : AddChar G Circle) (g : G) : ℂ := (χ g : ℂ)

theorem ch_add (χ : AddChar G Circle) (g h : G) :
    ch χ (g+h) = ch χ g * ch χ h := by
  unfold ch
  rw [χ.map_add_eq_mul, Circle.coe_mul]

theorem ch_unit (χ : AddChar G Circle) (g : G) :
    (ch χ g).re^2 + (ch χ g).im^2 = 1 := by
  simpa [ch, Complex.normSq_apply, pow_two] using Circle.normSq_coe (χ g)

def density (S : Finset ℝ) (b : ℝ → ℝ) (χ : AddChar G Circle) (lab : ℝ → G) : Poly :=
  gram S (fun x => b x * (ch χ (lab x)).re) (fun x => b x * (ch χ (lab x)).im)

theorem density_nonneg (S : Finset ℝ) (b : ℝ → ℝ) (χ : AddChar G Circle)
    (lab : ℝ → G) (t : ℝ) : 0 ≤ eval (density S b χ lab) t :=
  gram_nonneg _ _ _ _

theorem density_ct (S : Finset ℝ) (b : ℝ → ℝ) (χ : AddChar G Circle) (lab : ℝ → G) :
    ct (density S b χ lab) = ∑ x ∈ S, b x ^ 2 := by
  rw [density, gram_ct]
  apply sum_congr rfl
  intro x hx
  calc
    _ = b x ^ 2 * ((ch χ (lab x)).re^2 + (ch χ (lab x)).im^2) := by ring
    _ = _ := by rw [ch_unit, mul_one]

private theorem density_dot (b : ℝ → ℝ) (χ : AddChar G Circle) (lab : ℝ → G)
    (v u : ℝ) (g : G) (h : lab u = lab v + g) :
    dot (fun x => b x * (ch χ (lab x)).re) (fun x => b x * (ch χ (lab x)).im) v u =
      (ch χ g).re * (b v * b u) := by
  simp only [dot]
  rw [h, ch_add]
  simp only [Complex.mul_re, Complex.mul_im]
  calc
    _ = (ch χ g).re * (b v*b u) * ((ch χ (lab v)).re^2+(ch χ (lab v)).im^2) := by ring
    _ = _ := by rw [ch_unit, mul_one]

/-- A constant label difference on actual shift pairs factors the exact
moment into its character real part times the scalar window overlap. -/
theorem density_moment (S : Finset ℝ) (b : ℝ → ℝ) (χ : AddChar G Circle)
    (lab : ℝ → G) (w : ℝ) (g : G)
    (h : ∀ v ∈ S, v+w ∈ S → lab (v+w) = lab v+g) :
    moment (density S b χ lab) w =
      (ch χ g).re * ∑ v ∈ S, if v+w ∈ S then b v*b (v+w) else 0 := by
  rw [density, gram_moment, mul_sum]
  apply sum_congr rfl
  intro v hv
  by_cases hm : v+w ∈ S
  · simp [hm, density_dot b χ lab v (v+w) g (h v hv hm)]
  · simp [hm]

variable {I : Type*} [Fintype I]

def freq (a : I → ℝ) (w : I → ℤ) : ℝ := ∑ i, (w i : ℝ) * a i
def tag (g : I → G) (w : I → ℤ) : G := ∑ i, w i • g i

theorem freq_add (a : I → ℝ) (x y : I → ℤ) :
    freq a (x+y) = freq a x + freq a y := by
  simp [freq, Int.cast_add, add_mul, sum_add_distrib]
theorem freq_sub (a : I → ℝ) (x y : I → ℤ) :
    freq a (x-y) = freq a x - freq a y := by
  simp [freq, Int.cast_sub, sub_mul, sum_sub_distrib]
theorem tag_add (g : I → G) (x y : I → ℤ) :
    tag g (x+y) = tag g x + tag g y := by
  simp [tag, add_zsmul, sum_add_distrib]
theorem tag_sub (g : I → G) (x y : I → ℤ) :
    tag g (x-y) = tag g x - tag g y := by
  simp [tag, sub_eq_add_neg, add_zsmul, sum_add_distrib]

def sound (a : I → ℝ) (g : I → G) : Prop :=
  ∀ w, freq a w = 0 → tag g w = 0

theorem label_eq_of_freq_eq (a : I → ℝ) (g : I → G) (hs : sound a g)
    (x y : I → ℤ) (h : freq a x = freq a y) : tag g x = tag g y := by
  have he : freq a (x-y) = 0 := by rw [freq_sub, h, sub_self]
  have hg := hs _ he
  rwa [tag_sub, sub_eq_zero] at hg

/-- Soundness on zero-frequency words makes the exact finite-support
character factor independent of the chosen representatives. -/
theorem word_density_moment (a : I → ℝ) (g : I → G) (hs : sound a g)
    (S : Finset ℝ) (b : ℝ → ℝ) (χ : AddChar G Circle) (rep : ℝ → I → ℤ)
    (hr : ∀ v ∈ S, freq a (rep v) = v) (w : I → ℤ) :
    moment (density S b χ (fun v => tag g (rep v))) (freq a w) =
      (ch χ (tag g w)).re * ∑ v ∈ S,
        if v+freq a w ∈ S then b v*b (v+freq a w) else 0 := by
  apply density_moment
  intro v hv hm
  have he : freq a (rep (v+freq a w)) = freq a (rep v+w) := by
    rw [hr _ hm, freq_add, hr _ hv]
  rw [label_eq_of_freq_eq a g hs _ _ he, tag_add]

#print axioms density_nonneg
#print axioms density_ct
#print axioms density_moment
#print axioms label_eq_of_freq_eq
#print axioms word_density_moment
end CyclePilotCharacterWindow
