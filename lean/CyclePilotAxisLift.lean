import CyclePilotRealIff
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators

/-! Local finite coordinate labels lift directly to actual cyclic indices.
The prime-axis proof needs only individual residue maps, not a cyclotomic
CRT basis or any root independence calculation. -/

open scoped BigOperators
namespace CyclePilotAxis
open Finset
variable {I : Type*} [DecidableEq I]
variable {N : ℕ} [NeZero N]
variable {p : I → ℕ} [∀ i, NeZero (p i)]

def axisPoint (d : ∀ i, p i ∣ N) (j : ZMod N) : ∀ i, ZMod (p i) :=
  fun i => ZMod.castHom (d i) (ZMod (p i)) j

theorem axisPoint_neg (d : ∀ i, p i ∣ N) (j : ZMod N) :
    axisPoint d (-j) = fun i => -axisPoint d j i := by
  funext i
  exact map_neg _ _

/-- The usual residue representative maps a finite interval bijectively
onto its cyclic residue group. -/
noncomputable def finResidue (q : ℕ) [NeZero q] : Fin q ≃ ZMod q :=
  Equiv.ofBijective (fun a => ((a:ℕ):ZMod q)) (by
    constructor
    · intro a b h
      apply Fin.ext
      have hh := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using hh
    · intro a
      exact ⟨⟨a.val,a.val_lt⟩,ZMod.natCast_zmod_val a⟩)

theorem finResidue_apply (q : ℕ) [NeZero q] (a : Fin q) :
    finResidue q a = ((a:ℕ):ZMod q) := rfl

theorem axis_other_divides (d : ∀ i, p i ∣ N) (hp : ∀ i, Nat.Prime (p i))
    (hinj : Function.Injective p) {i k : I} (hk : k ≠ i) : p k ∣ N/p i := by
  have hd : p k ∣ (N/p i)*p i := by rw [Nat.div_mul_cancel (d i)]; exact d k
  rcases (hp k).dvd_mul.mp hd with h | h
  · exact h
  · exact False.elim (hk (hinj ((Nat.prime_dvd_prime_iff_eq (hp k) (hp i)).mp h)))

theorem axis_step_nonzero (d : ∀ i, p i ∣ N)
    (hsq : ∀ i, ¬ p i*p i ∣ N) (i : I) :
    ((N/p i:ℕ):ZMod (p i)) ≠ 0 := by
  intro h
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h
  apply hsq i
  refine ⟨a,?_⟩
  calc
    N = (N/p i)*p i := (Nat.div_mul_cancel (d i)).symm
    _ = (p i*p i)*a := by rw [ha]; ring

/-- Shifting along a prime fibre only changes its actual prime coordinate. -/
theorem axisPoint_fibre_shift (d : ∀ i, p i ∣ N)
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (i : I) (j : ZMod N) (l : ℕ) :
    axisPoint d (j+l • ((N/p i:ℕ):ZMod N)) =
      Function.update (axisPoint d j) i
        (axisPoint d j i + l • ((N/p i:ℕ):ZMod (p i))) := by
  funext k
  by_cases hk : k=i
  · subst k
    simp only [axisPoint, map_add, map_nsmul, map_natCast, Function.update_self]
  · have hz : ((N/p i:ℕ):ZMod (p k))=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (axis_other_divides d hp hinj hk)
    simp only [axisPoint, map_add, map_nsmul, map_natCast, hz, nsmul_zero, add_zero,
      Function.update_of_ne hk]

/-- Coordinate-fibre zero implies actual prime-fibre zero, with no
assumed CRT bijection: the moving coordinate is a permutation because
the prime appears to the first power in N. -/
theorem axis_label_fibre_zero {A : Type*} [AddCommGroup A]
    (d : ∀ i, p i ∣ N) (hp : ∀ i, Nat.Prime (p i))
    (hinj : Function.Injective p) (hsq : ∀ i, ¬ p i*p i ∣ N)
    (g : (∀ i, ZMod (p i)) → A)
    (hg : ∀ x i, ∑ y : ZMod (p i), g (Function.update x i y)=0)
    (i : I) (j : ZMod N) :
    ∑ l : Fin (p i), g (axisPoint d (j+(l:ℕ) • ((N/p i:ℕ):ZMod N)))=0 := by
  letI : Fact (Nat.Prime (p i)) := ⟨hp i⟩
  let h : ZMod (p i) := ((N/p i:ℕ):ZMod (p i))
  let e : Fin (p i) ≃ ZMod (p i) := (finResidue (p i)).trans
    ((Equiv.mulRight₀ h (axis_step_nonzero d hsq i)).trans
      (Equiv.addLeft (axisPoint d j i)))
  have he (l : Fin (p i)) : e l = axisPoint d j i + (l:ℕ) • h := by
    change axisPoint d j i + finResidue (p i) l * h = _
    rw [finResidue_apply, nsmul_eq_mul]
  calc
    _ = ∑ l : Fin (p i), g (Function.update (axisPoint d j) i (e l)) := by
      apply sum_congr rfl
      intro l hl
      rw [axisPoint_fibre_shift d hp hinj, he]
    _ = ∑ y : ZMod (p i), g (Function.update (axisPoint d j) i y) := e.sum_comp (fun y => g (Function.update (axisPoint d j) i y))
    _ = 0 := hg _ _

/-- Actual cycle spectral relation preservation from a coordinate-fibre
certificate, with all prime factors covered. -/
theorem axis_label_real_relation {A : Type*} [AddCommGroup A]
    (hN : 1<N) (d : ∀ i, p i ∣ N) (hp : ∀ i, Nat.Prime (p i))
    (hinj : Function.Injective p) (hsq : ∀ i, ¬ p i*p i ∣ N)
    (hcover : ∀ q : ℕ, Nat.Prime q → q∣N → ∃ i, p i=q)
    (g : (∀ i, ZMod (p i)) → A)
    (hs : ∀ x, g (fun i => -x i)=g x)
    (hg : ∀ x i, ∑ y : ZMod (p i), g (Function.update x i y)=0)
    (hz : ∀ j, CyclePilotFourier.eigenvalue j=0 → g (axisPoint d j)=0)
    (v : ZMod N → ℤ) (hv : ∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j=0) :
    CyclePilotProjection.pair v (fun j => g (axisPoint d j))=0 := by
  apply CyclePilotProjection.real_relation_all_orders hN v _ hv
  · intro j
    rw [axisPoint_neg, hs]
  · intro q hq hd j
    obtain ⟨i,hi⟩ := hcover q hq hd
    subst q
    exact axis_label_fibre_zero d hp hinj hsq g hg i j
  · exact hz

/-- A finite list of pairwise coprime moduli combines congruences without
constructing a CRT inverse. -/
theorem modEq_product (xs : List ℕ) (hc : xs.Pairwise Nat.Coprime)
    (a b : ℕ) (hm : ∀ q∈xs, a ≡ b [MOD q]) : a ≡ b [MOD xs.prod] := by
  induction xs with
  | nil => exact Nat.modEq_one
  | cons q qs ih =>
    have hc' := List.pairwise_cons.mp hc
    have hcop : q.Coprime qs.prod := Nat.coprime_list_prod_right_iff.mpr hc'.1
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hm q (by simp),ih hc'.2 (fun r hr => hm r (by simp [hr]))⟩

theorem prime_list_pairwise (xs : List ℕ) (hn : xs.Nodup)
    (hp : ∀ q∈xs, Nat.Prime q) : xs.Pairwise Nat.Coprime := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    have hn' := List.nodup_cons.mp hn
    refine List.pairwise_cons.mpr ⟨?_,ih hn'.2 (fun r hr=>hp r (by simp [hr]))⟩
    intro r hr
    have hq := hp q (by simp)
    have hpr := hp r (by simp [hr])
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    exact hn'.1 (((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd) ▸ hr)

theorem axisPoint_natCast_val (d : ∀ i, p i ∣ N) (x : ZMod N) (i : I) :
    axisPoint d x i = (x.val:ZMod (p i)) := by
  change ZMod.castHom (d i) (ZMod (p i)) x = _
  calc
    _ = ZMod.castHom (d i) (ZMod (p i)) (x.val:ZMod N) := by rw [ZMod.natCast_zmod_val]
    _ = _ := map_natCast _ _

/-- If the prime cover is complete for a squarefree order, the actual
coordinate map is injective. No simultaneous CRT inverse is needed. -/
theorem axisPoint_injective_squarefree (d : ∀ i, p i ∣ N) (hsq : Squarefree N)
    (hcover : ∀ q : ℕ, Nat.Prime q → q∣N → ∃ i, p i=q) :
    Function.Injective (axisPoint d) := by
  intro x y hxy
  have hn := hsq.nodup_primeFactorsList
  have hp := prime_list_pairwise N.primeFactorsList hn (fun q hq => Nat.prime_of_mem_primeFactorsList hq)
  have hmod : ∀ q ∈ N.primeFactorsList, x.val ≡ y.val [MOD q] := by
    intro q hq
    obtain ⟨i,hi⟩ := hcover q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
    subst q
    have hh := congrFun hxy i
    rw [axisPoint_natCast_val, axisPoint_natCast_val] at hh
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
  have hh := modEq_product N.primeFactorsList hp x.val y.val hmod
  rw [Nat.prod_primeFactorsList (NeZero.ne N)] at hh
  have he := (ZMod.natCast_eq_natCast_iff x.val y.val N).mpr hh
  simpa only [ZMod.natCast_zmod_val] using he

/-- Reflection-injective coordinate labels distinguish actual cyclic
indices up to reflection on squarefree orders. -/
theorem axis_label_reflection_injective {A : Type*}
    (d : ∀ i, p i ∣ N) (hsq : Squarefree N)
    (hcover : ∀ q : ℕ, Nat.Prime q → q∣N → ∃ i, p i=q)
    (g : (∀ i, ZMod (p i)) → A)
    (hg : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i))
    (x y : ZMod N) (h : g (axisPoint d x)=g (axisPoint d y)) :
    y=x ∨ y= -x := by
  have hi := axisPoint_injective_squarefree d hsq hcover
  rcases hg _ _ h with he|he
  · exact Or.inl (hi he)
  · rw [← axisPoint_neg] at he
    exact Or.inr (hi he)

#print axioms modEq_product
#print axioms prime_list_pairwise
#print axioms axisPoint_natCast_val
#print axioms axisPoint_injective_squarefree
#print axioms axis_label_reflection_injective
#print axioms axisPoint_neg
#print axioms finResidue
#print axioms axis_other_divides
#print axioms axis_step_nonzero
#print axioms axisPoint_fibre_shift
#print axioms axis_label_fibre_zero
#print axioms axis_label_real_relation

end CyclePilotAxis

