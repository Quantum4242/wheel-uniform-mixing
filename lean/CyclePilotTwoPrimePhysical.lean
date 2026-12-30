import CyclePilotOddAxisPhysical
import CyclePilotTwoPrimeBertrand

/-! Two prime tensor labels are lifted to the physical odd cycle without
requiring the caller to build a dependent product or CRT inverse. -/
noncomputable section
namespace CyclePilotAxis
open Finset
variable {p q : ℕ} [NeZero (p*q)] [NeZero p] [NeZero q]
variable {F : Type*} [Fintype F] [DecidableEq F] [AddCommGroup F]

theorem finiteUniform_two_prime_tensor
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p≠q)
    (hop : Odd p) (hoq : Odd q) (hn : 3≤p*q)
    (L : ZMod p → ZMod q → F)
    (hs : ∀ a b, L (-a) (-b)=L a b)
    (hf : ∀ b, ∑ a, L a b=0) (hg : ∀ a, ∑ b, L a b=0)
    (hinj : ∀ a b x y, L a x=L b y → (a=b ∧ x=y) ∨ (a= -b ∧ x= -y))
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<p*q) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (p*q),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / (p*q:ℕ) := by
  let ps : Bool → ℕ := fun b => if b then p else q
  letI (i : Bool) : NeZero (ps i) := by cases i <;> dsimp [ps] <;> infer_instance
  let d : ∀ i, ps i∣p*q := fun i => by cases i <;> simp [ps]
  have hp' (i : Bool) : Nat.Prime (ps i) := by cases i <;> assumption
  have hi : Function.Injective ps := by
    intro i j h
    cases i <;> cases j <;> simp_all [ps]
  have hsq : Squarefree (p*q) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq)).mpr ⟨hp.squarefree,hq.squarefree⟩
  have hc (r : ℕ) (hr : Nat.Prime r) (hd : r∣p*q) : ∃ i, ps i=r := by
    rcases hr.dvd_mul.mp hd with h|h
    · exact ⟨true,((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm⟩
    · exact ⟨false,((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm⟩
  let g : (∀ i : Bool, ZMod (ps i)) → F := fun x => L (x true) (x false)
  have hgs (x : ∀ i : Bool, ZMod (ps i)) : g (fun i=> -x i)=g x := hs _ _
  have hgf (x : ∀ i : Bool, ZMod (ps i)) (i : Bool) :
      ∑ y : ZMod (ps i), g (Function.update x i y)=0 := by
    cases i
    · simp only [g, Function.update_self, Function.update_of_ne (by decide : true≠false)]
      change (∑ y : ZMod q, L (x true) y)=0
      exact hg (x true)
    · simp only [g, Function.update_self, Function.update_of_ne (by decide : false≠true)]
      change (∑ y : ZMod p, L y (x false))=0
      exact hf (x false)
  have hgi (x y : ∀ i : Bool, ZMod (ps i)) (hxy : g x=g y) :
      y=x ∨ y=(fun i=> -x i) := by
    rcases hinj _ _ _ _ hxy with h|h
    · left
      funext i
      cases i
      · exact h.2.symm
      · exact h.1.symm
    · right
      funext i
      cases i
      · have := congrArg Neg.neg h.2
        simpa using this.symm
      · have := congrArg Neg.neg h.1
        simpa using this.symm
  let f : ZMod (p*q) → F := fun j=>g (axisPoint d j)
  have hr (v : ZMod (p*q) → ℤ) (hv : ∑ j,(v j:ℂ)*CyclePilotFourier.eigenvalue j=0) :
      CyclePilotProjection.pair v f=0 :=
    axis_label_real_relation (by omega) d hp' hi
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (hp' i)) hc g hgs hgf
      (fun j hj=>False.elim (odd_eigenvalue_ne_zero (hop.mul hoq) j hj)) v hv
  have hfsep (x y : ZMod (p*q)) (hxy : f x=f y) : y=x ∨ y= -x :=
    axis_label_reflection_injective d hsq hc g hgi x y hxy
  exact finiteUniform_odd_reflection_label hn (hop.mul hoq) f hr hfsep hm hmn

/-- Every product of distinct primes p<q, p≥5, has an exact finite
strictly positive-time uniform mixing law. The harmonic label and its
strict cardinal margin are supplied by the verified Bertrand theorem. -/
theorem finiteUniform_two_prime {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp5 : 5≤p) (hpq : p<q) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (p*q),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / (p*q:ℕ) := by
  have hp : Nat.Prime p := Fact.out
  have hq : Nat.Prime q := Fact.out
  letI : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨m,hm,hmq,hcard,L,hL,hf,hg⟩ := CyclePilotTwoPrime.prime_pair_label p q hp5 hpq
  letI : Fact m.Prime := ⟨hm⟩
  have hm1 : 1<Fintype.card (ZMod p × ZMod m) := by
    rw [Fintype.card_prod,ZMod.card,ZMod.card]
    have := hm.two_le
    nlinarith
  have hn : 3≤p*q := by have := hq.two_le; nlinarith
  exact finiteUniform_two_prime_tensor hp hq hpq.ne
    (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega)) hn L
    (fun a b => (hL (-a) a (-b) b).mpr (Or.inr ⟨rfl,rfl⟩))
    hf hg (fun a b x y => (hL a b x y).mp) hm1 hcard

#print axioms finiteUniform_two_prime_tensor
#print axioms finiteUniform_two_prime
end CyclePilotAxis

