import CyclePilotAxisLift

/-! A directly usable squarefree odd-order coordinate certificate.
The prime index type and residue maps are supplied canonically, and
the zero-eigenvalue premise disappears for odd order. -/

open scoped BigOperators
namespace CyclePilotAxis
open AddChar
variable {N : ℕ} [NeZero N]

theorem odd_eigenvalue_ne_zero (ho : Odd N) (j : ZMod N) :
    CyclePilotFourier.eigenvalue j ≠ 0 := by
  intro hz
  change ZMod.stdAddChar j + ZMod.stdAddChar (-j)=0 at hz
  have hprod : ZMod.stdAddChar j * ZMod.stdAddChar (-j)=1 := by
    rw [← map_add_eq_mul, add_neg_cancel, map_zero_eq_one]
  have hh : ZMod.stdAddChar (j+j) = -1 := by
    rw [map_add_eq_mul]
    linear_combination ZMod.stdAddChar j * hz - hprod
  have hp : (ZMod.stdAddChar (j+j) : ℂ)^N = 1 := by
    rw [← map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  rw [hh, ho.neg_one_pow] at hp
  norm_num at hp

abbrev PrimeAxis (N : ℕ) := {p : ℕ // p ∈ N.primeFactors}

theorem primeAxis_prime (i : PrimeAxis N) : Nat.Prime i.val :=
  (Nat.mem_primeFactors.mp i.property).1

theorem primeAxis_dvd (i : PrimeAxis N) : i.val ∣ N :=
  (Nat.mem_primeFactors.mp i.property).2.1

instance primeAxis_neZero (i : PrimeAxis N) : NeZero i.val :=
  ⟨(primeAxis_prime i).ne_zero⟩

theorem primeAxis_cover (q : ℕ) (hq : Nat.Prime q) (hd : q∣N) :
    ∃ i : PrimeAxis N, i.val=q :=
  ⟨⟨q,(Nat.mem_primeFactors_of_ne_zero (NeZero.ne N)).mpr ⟨hq,hd⟩⟩,rfl⟩

def primeCoordinates (j : ZMod N) : ∀ i : PrimeAxis N, ZMod i.val :=
  axisPoint (p:=Subtype.val) primeAxis_dvd j

/-- Concrete prime-axis certificate: construct only a harmonic,
reflection-injective label on the dependent finite product. This theorem
provides actual ring labels with both spectral soundness and reflection
separation. It covers every odd squarefree order. -/
theorem odd_squarefree_axis_certificate {A : Type*} [AddCommGroup A]
    (hN : 1<N) (ho : Odd N) (hsq : Squarefree N)
    (g : (∀ i : PrimeAxis N, ZMod i.val) → A)
    (hs : ∀ x, g (fun i => -x i)=g x)
    (hg : ∀ x i, ∑ y : ZMod i.val, g (Function.update x i y)=0)
    (hinj : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i)) :
    (∀ v : ZMod N → ℤ, (∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j)=0 →
      CyclePilotProjection.pair v (fun j => g (primeCoordinates j))=0) ∧
    (∀ x y : ZMod N, g (primeCoordinates x)=g (primeCoordinates y) →
      y=x ∨ y= -x) := by
  constructor
  · intro v hv
    apply axis_label_real_relation hN primeAxis_dvd primeAxis_prime
      Subtype.val_injective (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i))
      primeAxis_cover g hs hg _ v hv
    intro j hj
    exact False.elim (odd_eigenvalue_ne_zero ho j hj)
  · intro x y hxy
    exact axis_label_reflection_injective primeAxis_dvd hsq primeAxis_cover g hinj x y hxy

#print axioms odd_eigenvalue_ne_zero
#print axioms primeAxis_prime
#print axioms primeAxis_dvd
#print axioms primeAxis_cover
#print axioms odd_squarefree_axis_certificate
end CyclePilotAxis

