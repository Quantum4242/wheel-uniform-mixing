import CyclePilotTwiceOddHaar
import CyclePilotPhaseCriterion

/-! Finite signed legal phases match Haar on any explicitly selected finite
family of real frequencies. Negative phase times are conjugate legal
phase points; they are not the final actual sampling times. -/
noncomputable section
namespace CyclePilotFiniteComplexHaar
open scoped BigOperators
open Finset CyclePilotTwiceOddHaar CyclePilotPhaseCriterion

private theorem exp_pair (x q : ℝ) :
    (q/2:ℝ)*(Circle.exp x:ℂ)+(q/2:ℝ)*(Circle.exp (-x):ℂ) =
      ((q*Real.cos x:ℝ):ℂ) := by
  rw [Circle.exp_neg,Circle.coe_inv_eq_conj]
  have he : (Circle.exp x:ℂ).re=Real.cos x := by rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,zero_mul, sub_zero,he]
    ring
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,zero_mul,add_zero]
    ring

/-- Exact complex Fourier moments of a finite probability law on signed
phase parameters. Indexing uses separate positive and negative copies of every actual time. -/
theorem finite_exp_haar {I : Type} [Fintype I] (ω : I→ℝ) :
    ∃ (n : ℕ) (τ : Fin n×Fin 2→ℝ) (q : Fin n×Fin 2→ℝ),
      (∀ j,0≤q j) ∧ (∑ j,q j=1) ∧
      ∀ i, (∑ j,(q j:ℂ)*(Circle.exp (ω i*τ j):ℂ))=
        if ω i=0 then 1 else 0 := by
  classical
  obtain ⟨T,w,_,_,hw,hm,havg⟩ := finite_cos_haar ω
  let t : Fin T.length→ℝ := fun j=>T[j.val]
  have hmem (j : Fin T.length) : t j∈T := List.get_mem T j
  have hsum (f : ℝ→ℝ) : (∑ j,f (t j))=(T.map f).sum := by
    have hmap : List.ofFn (fun j=>f (t j))=T.map f := by
      simpa only [List.map_ofFn,t,Function.comp_def] using congrArg (List.map f) (List.ofFn_getElem (xs:=T))
    rw [← hmap,List.sum_ofFn]
  let τ : Fin T.length×Fin 2→ℝ := fun j=>if j.2=0 then t j.1 else -t j.1
  let q : Fin T.length×Fin 2→ℝ := fun j=>w (t j.1)/2
  refine ⟨T.length,τ,q,fun j=>div_nonneg (hw _ (hmem j.1)) (by norm_num),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [q,Fin.sum_univ_two]
    simp_rw [show ∀ x:ℝ,x/2+x/2=x by intro; ring]
    rw [hsum,hm]
  · intro i
    rw [Fintype.sum_prod_type]
    have hh (j : Fin T.length) :
        ∑ b : Fin 2,(q (j,b):ℂ)*(Circle.exp (ω i*τ (j,b)):ℂ) =
          ((w (t j)*Real.cos (ω i*t j):ℝ):ℂ) := by
      simp only [Fin.sum_univ_two,q,τ,if_pos rfl,show (1:Fin 2)≠0 by decide,
        if_false,mul_neg]
      exact exp_pair _ _
    simp_rw [hh]
    rw [← Complex.ofReal_sum,hsum (fun t=>w t*Real.cos (ω i*t)),havg i]
    split_ifs <;> norm_num <;> assumption

#print axioms finite_exp_haar
end CyclePilotFiniteComplexHaar
