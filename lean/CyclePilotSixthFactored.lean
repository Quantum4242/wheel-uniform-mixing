import CyclePilotSixthCertificate

/-! Exact table factorization for finite sixth-character certificates.
Separates the low-modulus dot products, per-atom row sums, and
large integer weight arithmetic. All supplied table entries are checked
by the concrete instance theorems. -/
namespace CyclePilotSixthCertificate
open Finset
variable {N d : ℕ} [NeZero N] {J : Type*} [Fintype J]

def atomRow (A : ZMod N → ZMod 6) (h : ZMod N) : ℤ :=
  ∑ x, cos2 (A (x+h) - A x)

def zeroCount (h : ZMod N) : ℤ :=
  ∑ x : ZMod N, if x+h=x ∨ x+h= -x then 2 else 0

theorem row_factored (f : ZMod N → Fin d → ZMod 6) (u : J → Fin d → ZMod 6)
    (W : J → ℤ) (D : ℤ) (h : ZMod N)
    (A : J → ZMod N → ZMod 6)
    (hA : ∀ j x, A j x = dot (u j) (f x)) :
    row f u W D h = ∑ j, W j * atomRow (A j) h + D * zeroCount h := by
  unfold row weighted atomRow zeroCount
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [hA,hA]
  congr 2
  change dotHom (u j) (f (x+h)-f x) = dotHom (u j) (f (x+h))-dotHom (u j) (f x)
  exact map_sub _ _ _

/-- The factored exact integer row checker with explicit verified tables. -/
theorem row_of_tables (f : ZMod N → Fin d → ZMod 6) (u : J → Fin d → ZMod 6)
    (W : J → ℤ) (D : ℤ)
    (A : J → ZMod N → ZMod 6) (R : J → ZMod N → ℤ)
    (hA : ∀ j x, A j x = dot (u j) (f x))
    (hR : ∀ j h, R j h = atomRow (A j) h)
    (hrow : ∀ h, h≠0 → ∑ j,W j*R j h+D*zeroCount h=0) :
    ∀ h, h≠0 → row f u W D h=0 := by
  intro h hh
  rw [row_factored f u W D h A hA]
  simpa only [hR] using hrow h hh

#print axioms row_factored
#print axioms row_of_tables
end CyclePilotSixthCertificate
