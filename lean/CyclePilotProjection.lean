import CyclePilotFourier

/-! Integer coefficient projections along finite cyclic fibres. The
operator statements use an arbitrary finite additive commutative group,
so they do not depend on choosing CRT coordinates. -/

open scoped BigOperators
namespace CyclePilotProjection
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]

def shift (h : G) (v : G → ℤ) : G → ℤ := fun j => v (j-h)

def pair {A : Type*} [AddCommGroup A] (v : G → ℤ) (f : G → A) : A :=
  ∑ j, v j • f j

theorem shift_pair {A : Type*} [AddCommGroup A] (h : G)
    (v : G → ℤ) (f : G → A) :
    pair (shift h v) f = ∑ j, v j • f (j+h) := by
  unfold pair shift
  let e : G ≃ G := Equiv.addRight h
  calc
    (∑ j, v (j-h) • f j) =
        ∑ j, v (e j-h) • f (e j) := (e.sum_comp _).symm
    _ = _ := by simp [e]

omit [Fintype G] in
theorem shift_comm (h k : G) (v : G → ℤ) :
    shift h (shift k v) = shift k (shift h v) := by
  funext j
  simp [shift, sub_sub, add_comm]

def fibreSum (p : ℕ) (h : G) (v : G → ℤ) : G → ℤ :=
  fun j => ∑ l : Fin p, shift ((l : ℕ) • h) v j

def cut (p : ℕ) (h : G) (v : G → ℤ) : G → ℤ :=
  fun j => (p : ℤ) * v j - fibreSum p h v j

def projection : List (ℕ × G) → (G → ℤ) → (G → ℤ)
  | [], v => v
  | (p,h)::ps, v => cut p h (projection ps v)

def mass (ps : List (ℕ × G)) : ℕ := (ps.map Prod.fst).prod

omit [Fintype G] in
theorem shift_cut (p : ℕ) (h k : G) (v : G → ℤ) :
    shift k (cut p h v) = cut p h (shift k v) := by
  funext j
  simp only [shift, cut, fibreSum]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  abel

omit [Fintype G] in
theorem shift_projection (ps : List (ℕ × G)) (h : G) (v : G → ℤ) :
    shift h (projection ps v) = projection ps (shift h v) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rcases a with ⟨p,k⟩
    simp only [projection, shift_cut, ih]

theorem fibreSum_pair_zero {A : Type*} [AddCommGroup A]
    (p : ℕ) (h : G) (v : G → ℤ) (f : G → A)
    (hf : ∀ j, ∑ l : Fin p, f (j+(l:ℕ) • h) = 0) :
    pair (fibreSum p h v) f = 0 := by
  unfold pair fibreSum
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  change (∑ l : Fin p, pair (shift ((l:ℕ) • h) v) f) = 0
  simp_rw [shift_pair]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, hf, smul_zero]
  simp

theorem cut_pair {A : Type*} [AddCommGroup A]
    (p : ℕ) (h : G) (v : G → ℤ) (f : G → A)
    (hf : ∀ j, ∑ l : Fin p, f (j+(l:ℕ) • h) = 0) :
    pair (cut p h v) f = (p : ℤ) • pair v f := by
  have hh := fibreSum_pair_zero p h v f hf
  unfold pair at hh ⊢
  simp_rw [cut, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hh, sub_zero]

theorem projection_pair {A : Type*} [AddCommGroup A]
    (ps : List (ℕ × G)) (v : G → ℤ) (f : G → A)
    (hf : ∀ a ∈ ps, ∀ j, ∑ l : Fin a.1, f (j+(l:ℕ) • a.2) = 0) :
    pair (projection ps v) f = ((mass ps : ℕ) : ℤ) • pair v f := by
  induction ps with
  | nil => simp [projection, mass]
  | cons a ps ih =>
    rcases a with ⟨p,h⟩
    rw [projection, cut_pair p h _ f (hf (p,h) (by simp))]
    rw [ih (fun a ha => hf a (by simp [ha]))]
    simp only [mass, List.map_cons, List.prod_cons, Nat.cast_mul, mul_smul]

/-- Exact cancellation with no division in the target group. This theorem
uses an arbitrary actual partition into equal-size fibres. -/
theorem constant_fibres_pair_zero {A B C : Type*} [AddCommGroup A]
    [Fintype B] [Fintype C] (e : B × C ≃ G)
    (v : G → ℤ) (f : G → A) (w : B → ℤ)
    (hv : ∀ b c, v (e (b,c)) = w b)
    (hf : ∀ b, ∑ c, f (e (b,c)) = 0) :
    pair v f = 0 := by
  unfold pair
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [hv, ← Finset.smul_sum, hf, smul_zero]
  simp

#print axioms shift_pair
#print axioms shift_comm
#print axioms shift_cut
#print axioms shift_projection
#print axioms fibreSum_pair_zero
#print axioms cut_pair
#print axioms projection_pair
#print axioms constant_fibres_pair_zero

end CyclePilotProjection

