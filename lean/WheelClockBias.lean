import WheelEvenSectorMoments

noncomputable section
namespace WheelClockBias
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelLabelLaw WheelOddReference
variable {n:ℕ} [NeZero n] {F:Type} [Fintype F] [DecidableEq F] [AddCommGroup F]

/-- Sign-tilted clock law. The conditional mean of the sign is x q
 times the imaginary part of the unit character at the hub's 1-tag. -/
def sw (x:ℝ) (u:ℂ) (b:Bool) : ℝ := (1+(if b then 1 else -1)*x*q n*u.im)/2

theorem sw_sum (x:ℝ) (u:ℂ) : ∑ b:Bool,sw (n:=n) x u b=1 := by simp [sw,Fintype.sum_bool]; ring

theorem sw_nonneg (x:ℝ) (hx:0≤x) (hq:0≤q n) (hsmall:x*q n≤1) (u:ℂ) (hu:‖u‖=1) (b:Bool) : 0≤sw (n:=n) x u b := by
  have hi : |u.im|≤1 := by simpa [hu] using Complex.abs_im_le_norm u
  have h := abs_le.mp hi
  have hp : 0≤x*q n := mul_nonneg hx hq
  cases b <;> simp [sw] <;> nlinarith [mul_nonneg hp (sub_nonneg.mpr h.2),mul_nonneg hp (by linarith : 0≤u.im+1)]

theorem zero_atom (g:I n→F) (h:g (p n)=g (r (0:ZMod n))) (ψ:AddChar F ℂ) (b:Bool) (hq:q n≠0) :
    coefficients (atom g ψ b) (0:ZMod n)=(if b then Complex.I else -Complex.I)*ψ (g (p n))/(q n:ℂ) := by
  have hqc:(q n:ℂ)≠0 := by exact_mod_cast hq
  cases b <;> simp [coefficients,atom,qtag,sign_coe,sign_inv_coe,char_coe,h] <;> field_simp [hqc] <;> ring

theorem bias_nonzero_pair (g:I n→F) (ψ:AddChar F ℂ) (x:ℝ) (i j:ZMod n) (hi:i≠0) (hj:j≠0) :
    ∑ b:Bool,(sw (n:=n) x (ψ (g (p n))) b:ℂ)*coefficients (atom g ψ b) i*starRingEnd ℂ (coefficients (atom g ψ b) j)=
      ψ (g (r i)-g (r j)) := by
  simp_rw [mul_assoc,atom_pair _ _ _ _ _ hi hj,← sum_mul,← Complex.ofReal_sum,sw_sum,Complex.ofReal_one,one_mul]

/-- The two constant-mode cross terms after averaging the tilted clock
sign. Reflection and hub tag agreement are the only structural inputs.
The product-to-sum readout is real and requires no orbit search. -/
theorem bias_hub_pair (g:I n→F) (ψ:AddChar F ℂ) (x:ℝ) (j:ZMod n) (hj:j≠0)
    (hh:g (p n)=g (r (0:ZMod n))) (hr:g (r (-j))=g (r j)) (hq:q n≠0) :
    ∑ b:Bool,(sw (n:=n) x (ψ (g (p n))) b:ℂ)*
      (coefficients (atom g ψ b) j*starRingEnd ℂ (coefficients (atom g ψ b) 0)+
       coefficients (atom g ψ b) 0*starRingEnd ℂ (coefficients (atom g ψ b) (-j))) =
    (x*((ψ (g (r j)-2 • g (p n))).re-(ψ (g (r j))).re):ℂ) := by
  have hqc:(q n:ℂ)≠0 := by exact_mod_cast hq
  let u := ψ (g (p n))
  let v := ψ (g (r j))
  have hu : ‖u‖=1 := by
    change ‖((AddChar.circleEquivComplex.symm ψ) (g (p n)):ℂ)‖=1
    exact Circle.norm_coe _
  have hu' : u.re*u.re+u.im*u.im=1 := by
    have h := congrArg (fun t:ℝ=>t^2) hu
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    norm_num at h ⊢
    exact h
  have hconj (a:F) : ψ (-a)=starRingEnd ℂ (ψ a) := by
    rw [← char_coe ψ (-a), AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,char_coe]
  have hv2 : ψ (g (r j)-2 • g (p n))=v*(starRingEnd ℂ u)^2 := by
    rw [sub_eq_add_neg,map_add_eq_mul,hconj,map_nsmul_eq_pow,map_pow]
  simp only [Fintype.sum_bool,zero_atom _ hh _ _ hq,atom_nonzero _ _ _ _ hj,atom_nonzero _ _ _ _ (neg_ne_zero.mpr hj),hr,hv2,sw]
  -- Both sides are elementary polynomials in the real and imaginary
  -- parts of u and v; |u|=1 provides the only relation.
  change _ = (x:ℂ)*(((v*(starRingEnd ℂ u)^2).re:ℂ)-(v.re:ℂ))
  apply Complex.ext
  · simp [u, v,sw,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,Complex.normSq_apply, pow_two]
    field_simp [hq]
    ring_nf
    change (ψ (g (p n))).re * (ψ (g (p n))).re + (ψ (g (p n))).im * (ψ (g (p n))).im = 1 at hu'
    linear_combination (-2*x*q n*(ψ (g (r j))).re)*hu'
  · simp [u,v,sw,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
    ring

#print axioms sw_nonneg
#print axioms bias_nonzero_pair
#print axioms bias_hub_pair
end WheelClockBias
