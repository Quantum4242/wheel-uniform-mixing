import PhysicalProduct
import ProjectorCore
import ElementaryCore

open scoped BigOperators Matrix
open Matrix
namespace ProductResonance
noncomputable section

def completeAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = j then 0 else 1

def completeProjection (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun _ _ => 1 / (n : ℂ)

theorem completeProjection_idem (n : ℕ) (hn : 0 < n) :
    completeProjection n * completeProjection n = completeProjection n := by
  ext i j
  simp [completeProjection, Matrix.mul_apply, nsmul_eq_mul]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem complete_resolution (n : ℕ) (hn : 0 < n) :
    CompleteOrthogonalIdempotents (![completeProjection n, 1-completeProjection n] :
      Fin 2 → Matrix (Fin n) (Fin n) ℂ) := by
  rw [CompleteOrthogonalIdempotents.pair_iff'ₛ]
  have h := completeProjection_idem n hn
  exact ⟨by rw [mul_sub,mul_one,h,sub_self],
    by rw [sub_mul,one_mul,h,sub_self], by abel⟩

theorem complete_evolution_entries (n : ℕ) (hn : 0 < n) (t : ℝ) (i j : Fin n) :
    physicalEvolution (completeAdj n) t i j =
      Complex.exp (-(t:ℂ)*Complex.I) *
      ((if i=j then 1 else 0) +
        (Complex.exp (((n:ℂ)*(t:ℂ))*Complex.I)-1)/(n:ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let P : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    ![completeProjection n,1-completeProjection n]
  let f : Fin 2 → ℂ := ![Complex.I*(t:ℂ)*((n:ℂ)-1), -(t:ℂ)*Complex.I]
  have hP : CompleteOrthogonalIdempotents P := complete_resolution n hn
  have hH : (Complex.I*(t:ℂ)) • completeAdj n = ∑ k, f k • P k := by
    ext a b
    simp [P,f,completeProjection,completeAdj,Fin.sum_univ_two,Matrix.one_apply]
    split <;> field_simp <;> ring
  rw [physicalEvolution,hH,exp_resolution P hP f]
  have he : Complex.exp (Complex.I*(t:ℂ)*((n:ℂ)-1)) =
     Complex.exp (-(t:ℂ)*Complex.I)*Complex.exp (((n:ℂ)*(t:ℂ))*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp [P,f,Fin.sum_univ_two,completeProjection, Matrix.one_apply,he]
  split <;> field_simp <;> ring

theorem complete_probability_readout (n : ℕ) (hn : 0 < n) (t : ℝ) (i j : Fin n) :
    Complex.normSq (physicalEvolution (completeAdj n) t i j) =
      completeReadout n (Real.cos ((n:ℝ)*t)) i j := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let z := Complex.exp (((n:ℂ)*(t:ℂ))*Complex.I)
  have hr : z.re = Real.cos ((n:ℝ)*t) := by
    dsimp [z]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hi : z.im = Real.sin ((n:ℝ)*t) := by
    dsimp [z]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hnorm : Complex.normSq (Complex.exp (-(t:ℂ)*Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hdivr : ((z-1)/(n:ℂ)).re = (z.re-1)/(n:ℝ) := by
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
  have hdivi : ((z-1)/(n:ℂ)).im = z.im/(n:ℝ) := by
    rw [Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
  rw [complete_evolution_entries n hn t i j,Complex.normSq_mul,hnorm,one_mul]
  change Complex.normSq ((if i=j then 1 else 0)+(z-1)/(n:ℂ)) = _
  rw [Complex.normSq_apply, Complex.add_re,Complex.add_im,hdivr,hdivi,hr,hi]
  have htr := Real.sin_sq_add_cos_sq ((n:ℝ)*t)
  unfold completeReadout
  split <;> simp_all <;> field_simp <;> nlinarith [Real.sin_sq_add_cos_sq ((n:ℝ)*t)]

end
end ProductResonance
#print axioms ProductResonance.complete_evolution_entries

#print axioms ProductResonance.complete_probability_readout

