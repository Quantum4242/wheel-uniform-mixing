import CyclePilotExceptionPhysicalPairs
import CyclePilotCoreRowLaw

/-! Reindexing actual physical row sums through the CRT, including
the zero-old-displacement contribution and the unique midpoint. -/
noncomputable section
namespace CyclePilotExceptionRowTransfer
open scoped BigOperators ComplexConjugate
open Finset CyclePilotExceptionLayout CyclePilotExceptionGrid CyclePilotExceptionFilteredMoments
open CyclePilotExceptionRowFormula CyclePilotExceptionOverlap CyclePilotPrimeIntroCRT
open CyclePilotCoreFiniteRetarget CyclePilotCoreRowLaw CyclePilotPhaseCriterion CyclePilotCorrelation
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (2*m)] [NeZero (m*p)]
variable {J A : Type} [Fintype J] [Fintype A]

def midpoint (n : ℕ) [NeZero n] (ho : Odd n) (v : ZMod n) : ZMod n :=
  Classical.choose (unique_reflection n ho v)

theorem midpoint_spec (n : ℕ) [NeZero n] (ho : Odd n) (v b : ZMod n) :
    b+v= -b ↔ b=midpoint n ho v :=
  Classical.choose_spec (unique_reflection n ho v) b

theorem midpoint_zero (n : ℕ) [NeZero n] (ho : Odd n) :
    midpoint n ho 0=0 :=
  ((midpoint_spec n ho 0 0).1 (by simp)).symm

theorem midpoint_ne_zero (n : ℕ) [NeZero n] (ho : Odd n) (v : ZMod n) (hv:v≠0) :
    midpoint n ho v≠0 := by
  intro hz
  have hm := (midpoint_spec n ho v 0).2 hz.symm
  simp at hm
  exact hv hm

theorem midpoint_mul (n : ℕ) [NeZero n] (ho : Odd n) (u v : ZMod n) :
    midpoint n ho (u*v)=u*midpoint n ho v := by
  symm
  apply (midpoint_spec n ho _ _).1
  rw [← mul_add,(midpoint_spec n ho v _).2 rfl,mul_neg]

theorem base_diff_zero (z : J→ZMod m→Circle) (q:J→ℝ) (hmass:∑ a,q a=1) :
    ∑ i : ZMod m,baseD z q (i+0) i=(m:ℂ) := by
  have he (i : ZMod m) : baseD z q i i=1 := by
    unfold baseD
    simp_rw [mul_assoc,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one,mul_one]
    exact_mod_cast hmass
  simp [he,ZMod.card]

theorem base_diff {δ : ℝ} {P : Finset ℤ} (L : FiniteMarginLaw m J δ P) (h : ZMod m) :
    ∑ i : ZMod m,baseD L.phase L.weight (i+h) i=
      if h=0 then (m:ℂ) else -(δ:ℂ) := by
  classical
  by_cases hh:h=0
  · subst h
    rw [if_pos rfl]
    exact base_diff_zero _ _ L.mass
  · rw [if_neg hh]
    unfold baseD
    rw [sum_comm]
    simpa only [mul_sum,mul_assoc] using L.difference h hh

theorem base_sum {δ : ℝ} {P : Finset ℤ} (L : FiniteMarginLaw m J δ P) (h : ZMod m) :
    ∑ i : ZMod m,baseS L.phase L.weight (i+h) i=0 := by
  unfold baseS
  rw [sum_comm]
  simpa only [mul_sum,mul_assoc] using L.anomalous h

theorem crt_row {B : Type*} [AddCommMonoid B] (hc : m.Coprime p)
    (F : (ZMod m×ZMod p)→(ZMod m×ZMod p)→B) (h:ZMod (m*p)) :
    ∑ x : ZMod (m*p),F (crt hc (x+h)) (crt hc x)=
      ∑ i : ZMod m,∑ c : ZMod p,F (i+(crt hc h).1,c+(crt hc h).2) (i,c) := by
  simp_rw [map_add]
  calc
    _ = ∑ x : ZMod m×ZMod p,F (x+crt hc h) x := (crt hc).toEquiv.sum_comp (fun x=>F (x+crt hc h) x)
    _ = _ := Fintype.sum_prod_type (fun x : ZMod m×ZMod p=>F (x+crt hc h) x)

theorem fixed_actual_diff {δ : ℝ} {P : Finset ℤ} (L : FiniteMarginLaw m J δ P)
    (hm : Odd m) (hp : Odd p) (hc : m.Coprime p)
    (R : Finset (ZMod p)) (hR : ∀ c,-c∈R ↔ c∈R)
    (Z : A→ZMod (m*p)→Circle) (Q : A→ℝ)
    (hD : ∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*conj (Z a y:ℂ))=
      differenceTarget R (baseD L.phase L.weight) (crt hc x) (crt hc y))
    (h : ZMod (m*p)) (hh : h≠0) :
    (∑ a,(Q a:ℂ)*∑ x,(Z a (x+h):ℂ)*conj (Z a x:ℂ))=
      (overlap R (crt hc h).2:ℂ)*(if (crt hc h).1=0 then (m:ℂ) else -(δ:ℂ))+
      if midpoint p hp (crt hc h).2∈R then 0 else 1 := by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [hD]
  rw [crt_row]
  have hd : (crt hc h).1≠0 ∨ (crt hc h).2≠0 := by
    by_contra! he
    apply hh
    apply (crt hc).injective
    rw [map_zero]
    exact Prod.ext he.1 he.2
  obtain ⟨b,hb,he⟩ := fixed_difference_row hm hp R hR (baseD L.phase L.weight) _ _ hd
  rw [he,base_diff L,(midpoint_spec p hp _ b).1 hb]

theorem fixed_actual_sum {δ : ℝ} {P : Finset ℤ} (L : FiniteMarginLaw m J δ P)
    (hc : m.Coprime p) (R : Finset (ZMod p)) (Z : A→ZMod (m*p)→Circle) (Q : A→ℝ)
    (hS : ∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*(Z a y:ℂ))=
      sumTarget R (baseS L.phase L.weight) (crt hc x) (crt hc y))
    (h : ZMod (m*p)) :
    ∑ a,(Q a:ℂ)*∑ x,(Z a (x+h):ℂ)*(Z a x:ℂ)=0 := by
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [hS]
  rw [crt_row,fixed_sum_row,base_sum L,mul_zero]

#print axioms midpoint_spec
#print axioms midpoint_mul
#print axioms base_diff
#print axioms fixed_actual_diff
#print axioms fixed_actual_sum
end CyclePilotExceptionRowTransfer
