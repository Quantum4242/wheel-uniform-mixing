import CyclePilotPrimeIntroCRT
import CyclePilotFiniteComplexHaar
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite Haar simulation for any finite list of full-root charge
vectors. A real projection chosen off a finite forbidden set suffices;
no root-grid norm estimates or actual independent-time density needed. -/
noncomputable section
namespace CyclePilotRootAuxiliaryHaar
open scoped BigOperators ComplexConjugate
open Finset CyclePilotFiniteComplexHaar CyclePilotPrimeIntroCRT
open CyclePilotProjection CyclePilotFourier AddChar
variable {m : ℕ} [NeZero m]

def plane (s : ℝ) (z : ℂ) : ℝ := z.re+s*z.im

theorem plane_separates {I : Type} [Fintype I] (c : I→ℂ) :
    ∃ s : ℝ, ∀ i,plane s (c i)=0 ↔ c i=0 := by
  classical
  let bad := (Finset.univ : Finset I).image (fun i=>-(c i).re/(c i).im)
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset bad
  refine ⟨s,fun i=>⟨?_,?_⟩⟩
  · intro h
    by_cases hi:(c i).im=0
    · apply Complex.ext
      · simpa [plane,hi] using h
      · simpa using hi
    · exfalso
      apply hs
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      apply (div_eq_iff hi).2
      unfold plane at h
      linarith
  · intro h
    simp [h,plane]

theorem finite_plane_haar {I : Type} [Fintype I] (c : I→ℂ) :
    ∃ (s : ℝ) (n : ℕ) (τ : Fin n×Fin 2→ℝ) (q : Fin n×Fin 2→ℝ),
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      ∀ i,(∑ j,(q j:ℂ)*(Circle.exp (plane s (c i)*τ j):ℂ))=
        if c i=0 then 1 else 0 := by
  obtain ⟨s,hs⟩ := plane_separates c
  obtain ⟨n,τ,q,hq,hqm,h⟩ := finite_exp_haar (fun i=>plane s (c i))
  exact ⟨s,n,τ,q,hq,hqm,fun i=>by simpa [hs i] using h i⟩

theorem finite_vector_haar {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] (c : I→K→ℂ) :
    ∃ (s : ℝ) (n : ℕ) (τ : Fin n×Fin 2→ℝ) (q : Fin n×Fin 2→ℝ),
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      ∀ i, (∑ a : K→Fin n×Fin 2,
        ((∏ k,q (a k)):ℝ) * (∏ k,(Circle.exp (plane s (c i k)*τ (a k)):ℂ))) =
        if ∀ k,c i k=0 then 1 else 0 := by
  classical
  obtain ⟨s,n,τ,q,hq,hqm,h⟩ := finite_plane_haar (fun i : I×K=>c i.1 i.2)
  refine ⟨s,n,τ,q,hq,hqm,?_⟩
  intro i
  simp_rw [Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k j=>(q j:ℂ)*(Circle.exp (plane s (c i k)*τ j):ℂ))]
  have hh (k : K) := h (i,k)
  simp_rw [hh]
  by_cases hz:∀ k,c i k=0
  · simp [hz]
  · rw [if_neg hz]
    push_neg at hz
    obtain ⟨k,hk⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem root_fibre_sum (r : ℕ) (hr : r.Prime) (hd : r∣m) (i : ZMod m) :
    ∑ l : Fin r, CyclePilotFourier.χ (i+(l:ℕ) • ((m/r:ℕ):ZMod m))=0 := by
  let q := m/r
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hd) hr.pos
  have hprim : IsPrimitiveRoot (CyclePilotFourier.χ (q:ZMod m)) r := by
    change IsPrimitiveRoot (chi (q:ZMod m)) r
    rw [← chi_one_pow]
    have hζ : IsPrimitiveRoot (CyclePilotFourier.χ (1:ZMod m)) (q*r) := by
      simpa only [q,Nat.div_mul_cancel hd] using CyclePilotPrimePowerPhysical.char_one_primitive (N:=m)
    exact IsPrimitiveRoot.pow (a:=q) (b:=r) (Nat.mul_pos hq hr.pos) hζ rfl
  calc
    _ = CyclePilotFourier.χ i * ∑ l : Fin r, CyclePilotFourier.χ (q:ZMod m)^(l:ℕ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      change ZMod.stdAddChar (i+(l:ℕ) • (q:ZMod m)) =
        ZMod.stdAddChar i * ZMod.stdAddChar (q:ZMod m)^(l:ℕ)
      rw [map_add_eq_mul,map_nsmul_eq_pow]
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun l : ℕ=>CyclePilotFourier.χ (q:ZMod m)^l) r,
        hprim.geom_sum_eq_zero hr.one_lt,mul_zero]

def aux (s t : ℝ) (i : ZMod m) : Additive Circle :=
  Additive.ofMul (Circle.exp (plane s (CyclePilotFourier.χ i)*t))

private theorem exp_sum {I : Type*} (S : Finset I) (f : I→ℝ) :
    Circle.exp (∑ i∈S,f i)=∏ i∈S,Circle.exp (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha,prod_insert ha,Circle.exp_add,ih]

theorem aux_harmonic (s t : ℝ) : Harmonic (fun i : ZMod m=>aux s t i) := by
  intro r hr hd i
  apply Additive.toMul.injective
  change (∏ l : Fin r,Circle.exp (plane s (CyclePilotFourier.χ (i+(l:ℕ) • ((m/r:ℕ):ZMod m)))*t))=1
  rw [← exp_sum,← sum_mul]
  have hp (f : Fin r→ℂ) : ∑ l,plane s (f l)=plane s (∑ l,f l) := by
    simp [plane,sum_add_distrib,mul_sum,Complex.re_sum,Complex.im_sum]
  rw [hp,root_fibre_sum r hr hd i]
  simp [plane,Circle.exp_zero]

#print axioms plane_separates
#print axioms finite_plane_haar
#print axioms finite_vector_haar
#print axioms root_fibre_sum
#print axioms aux_harmonic
end CyclePilotRootAuxiliaryHaar
