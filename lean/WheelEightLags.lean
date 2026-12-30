import WheelEightClock
import WheelPhysical
import WheelLagRank

noncomputable section
namespace WheelEightLags
open scoped BigOperators
open Finset WheelPhaseLaw CyclePilotPhaseCriterion CyclePilotCorrelation WheelLabelLaw
set_option maxHeartbeats 1500000

def vec (x:Circle) (j:ZMod 8) : ℂ :=
  ([1/3,(x:ℂ),1,starRingEnd ℂ (x:ℂ),-1,starRingEnd ℂ (x:ℂ),1,(x:ℂ)]:List ℂ)[j.val]!

def lagForm (x:Circle) (d:ZMod 8) : ℂ :=
  if d.val%2=1 then (8/3:ℝ)*(x:ℂ).re
  else if d.val=4 then 8*((x:ℂ).re^2-1/3)
  else 4*((x:ℂ).re^2-1/3)

theorem vec_lags (x:Circle) (d:ZMod 8) (hd:d≠0) :
    WheelFourier.corr (vec x) d=lagForm x d := by
  have hnorm : (x:ℂ).re^2+(x:ℂ).im^2=1 := by
    simpa only [Complex.normSq_apply,pow_two] using Circle.normSq_coe x
  unfold WheelFourier.corr
  have he : (∑ j:ZMod 8,vec x (j+d)*starRingEnd ℂ (vec x j))=
      ∑ j:Fin 8,vec x (ZMod.finEquiv 8 j+d)*starRingEnd ℂ (vec x (ZMod.finEquiv 8 j)) :=
      (ZMod.finEquiv 8).sum_comp (fun j=>vec x (j+d)*starRingEnd ℂ (vec x j)) |>.symm
  rw [he]
  fin_cases d
  · exact False.elim (hd rfl)
  all_goals
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change ((x:ℂ) * starRingEnd ℂ (1/3:ℂ) + ((1:ℂ) * starRingEnd ℂ (x:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (1:ℂ) + ((-1:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (-1:ℂ) + ((1:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((x:ℂ) * starRingEnd ℂ (1:ℂ) + ((1/3:ℂ) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (1:ZMod 8)
    unfold lagForm
    rw [show (1:ZMod 8).val=1 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  · change ((1:ℂ) * starRingEnd ℂ (1/3:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (x:ℂ) + ((-1:ℂ) * starRingEnd ℂ (1:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((1:ℂ) * starRingEnd ℂ (-1:ℂ) + ((x:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((1/3:ℂ) * starRingEnd ℂ (1:ℂ) + ((x:ℂ) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (2:ZMod 8)
    unfold lagForm
    rw [show (2:ZMod 8).val=2 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  · change ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (1/3:ℂ) + ((-1:ℂ) * starRingEnd ℂ (x:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (1:ℂ) + ((1:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((x:ℂ) * starRingEnd ℂ (-1:ℂ) + ((1/3:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((x:ℂ) * starRingEnd ℂ (1:ℂ) + ((1:ℂ) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (3:ZMod 8)
    unfold lagForm
    rw [show (3:ZMod 8).val=3 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  · change ((-1:ℂ) * starRingEnd ℂ (1/3:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (x:ℂ) + ((1:ℂ) * starRingEnd ℂ (1:ℂ) + ((x:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((1/3:ℂ) * starRingEnd ℂ (-1:ℂ) + ((x:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((1:ℂ) * starRingEnd ℂ (1:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (4:ZMod 8)
    unfold lagForm
    rw [show (4:ZMod 8).val=4 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  · change ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (1/3:ℂ) + ((1:ℂ) * starRingEnd ℂ (x:ℂ) + ((x:ℂ) * starRingEnd ℂ (1:ℂ) + ((1/3:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((x:ℂ) * starRingEnd ℂ (-1:ℂ) + ((1:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (1:ℂ) + ((-1:ℂ) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (5:ZMod 8)
    unfold lagForm
    rw [show (5:ZMod 8).val=5 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  · change ((1:ℂ) * starRingEnd ℂ (1/3:ℂ) + ((x:ℂ) * starRingEnd ℂ (x:ℂ) + ((1/3:ℂ) * starRingEnd ℂ (1:ℂ) + ((x:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((1:ℂ) * starRingEnd ℂ (-1:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((-1:ℂ) * starRingEnd ℂ (1:ℂ) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (6:ZMod 8)
    unfold lagForm
    rw [show (6:ZMod 8).val=6 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
  · change ((x:ℂ) * starRingEnd ℂ (1/3:ℂ) + ((1/3:ℂ) * starRingEnd ℂ (x:ℂ) + ((x:ℂ) * starRingEnd ℂ (1:ℂ) + ((1:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (-1:ℂ) + ((-1:ℂ) * starRingEnd ℂ (starRingEnd ℂ (x:ℂ)) + ((starRingEnd ℂ (x:ℂ)) * starRingEnd ℂ (1:ℂ) + ((1:ℂ) * starRingEnd ℂ (x:ℂ) + 0)))))))) = lagForm x (7:ZMod 8)
    unfold lagForm
    rw [show (7:ZMod 8).val=7 by decide]
    norm_num
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.div_re,Complex.div_im,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;> nlinarith
#print axioms vec_lags
end WheelEightLags
