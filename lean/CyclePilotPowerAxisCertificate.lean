import CyclePilotPowerAxis
import CyclePilotSquarefreeAxis

/-! Actual composite-axis injectivity and the complete odd-order
spectral certificate once finite prime-power factors are given. -/

open scoped BigOperators
namespace CyclePilotAxis
variable {I : Type*} [DecidableEq I]
variable {N : ℕ} [NeZero N]
variable {p q : I → ℕ} [∀ i, NeZero (p i)] [∀ i, NeZero (q i*p i)]

/-- Congruence combination proves injection of the actual coordinate map
for any supplied pairwise coprime product of axes. -/
theorem power_axisPoint_injective (d : ∀ i, q i*p i ∣ N)
    (xs : List ℕ) (hprod : xs.prod=N) (hc : xs.Pairwise Nat.Coprime)
    (hcover : ∀ m ∈ xs, ∃ i, q i*p i=m) :
    Function.Injective (axisPoint d) := by
  intro x y hxy
  have hm : ∀ m ∈ xs, x.val ≡ y.val [MOD m] := by
    intro m hm
    obtain ⟨i,hi⟩ := hcover m hm
    subst m
    have hh := congrFun hxy i
    rw [axisPoint_natCast_val, axisPoint_natCast_val] at hh
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
  have hh := modEq_product xs hc x.val y.val hm
  rw [hprod] at hh
  have he := (ZMod.natCast_eq_natCast_iff x.val y.val N).mpr hh
  simpa only [ZMod.natCast_zmod_val] using he

/-- Complete actual odd-order label certificate given a factorization
into prime-power axes, harmonic local top fibres, and reflection separation. -/
theorem odd_power_axis_certificate {A : Type*} [AddCommGroup A]
    (hN : 1<N) (ho : Odd N)
    (d : ∀ i, q i*p i ∣ N) (hp : ∀ i, Nat.Prime (p i))
    (hother : ∀ i k, k≠i → q k*p k∣N/p i)
    (hunit : ∀ i, ¬ p i∣N/(q i*p i))
    (hprimecover : ∀ r : ℕ, Nat.Prime r → r∣N → ∃ i, p i=r)
    (xs : List ℕ) (hprod : xs.prod=N) (hc : xs.Pairwise Nat.Coprime)
    (hcover : ∀ m∈xs, ∃ i, q i*p i=m)
    (g : (∀ i, ZMod (q i*p i)) → A)
    (hs : ∀ x, g (fun i => -x i)=g x)
    (hg : ∀ x i, ∑ l : Fin (p i), g
      (Function.update x i (x i+(l:ℕ) • (q i:ZMod (q i*p i))))=0)
    (hinj : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i)) :
    (∀ v : ZMod N → ℤ, (∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j)=0 →
      CyclePilotProjection.pair v (fun j => g (axisPoint d j))=0) ∧
    (∀ x y : ZMod N, g (axisPoint d x)=g (axisPoint d y) →
      y=x ∨ y= -x) := by
  constructor
  · intro v hv
    apply CyclePilotProjection.real_relation_all_orders hN v _ hv
    · intro j
      rw [axisPoint_neg, hs]
    · intro r hr hd j
      obtain ⟨i,hi⟩ := hprimecover r hr hd
      subst r
      exact power_axis_label_fibre_zero d hp hother hunit g hg i j
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero ho j hj)
  · intro x y hxy
    have h := power_axisPoint_injective d xs hprod hc hcover
    rcases hinj _ _ hxy with hh|hh
    · exact Or.inl (h hh)
    · rw [← axisPoint_neg] at hh
      exact Or.inr (h hh)

#print axioms power_axisPoint_injective
#print axioms odd_power_axis_certificate
end CyclePilotAxis

