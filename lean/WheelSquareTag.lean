import WheelSmall
import CyclePilotCanonicalPowerAxis

noncomputable section
namespace WheelSquareTag
open scoped BigOperators
open Finset CyclePilotCharacterWindow CyclePilotCorrelation WheelPhaseLaw WheelLabelLaw WheelCycleLift
open CyclePilotAxis CyclePilotRadical CyclePilotProjection CyclePilotResidueBlock
variable {n:ℕ} [NeZero n]

/-- A one-axis signed indicator difference, with no overlapping positive
and negative supports when the prime is odd. -/
def axisMask {p q:ℕ} (x:ZMod (q*p)) : ℤ :=
  (if x=0 then 1 else 0) - (if x=(q:ZMod (q*p)) then 1 else 0)

private theorem axis_step_order {p q:ℕ} [NeZero (q*p)] :
    p • (q:ZMod (q*p))=0 := by
  rw [nsmul_eq_mul,← Nat.cast_mul,mul_comm p q,ZMod.natCast_self]

theorem axisMask_fibre {p q:ℕ} [NeZero (q*p)] (hp:0<p) (x:ZMod (q*p)) :
    ∑ l:Fin p,axisMask (x+(l:ℕ) • (q:ZMod (q*p)))=0 := by
  classical
  let f : ℕ→ℤ := fun l=>if x+l • (q:ZMod (q*p))=0 then 1 else 0
  let g : ℕ→ℤ := fun l=>if x+l • (q:ZMod (q*p))=(q:ZMod (q*p)) then 1 else 0
  have hfg (l:ℕ) : g (l+1)=f l := by
    dsimp [g,f]
    rw [add_nsmul,one_nsmul,← add_assoc]
    have hh : x+l • (q:ZMod (q*p)) + q = (q:ZMod (q*p)) ↔ x+l • (q:ZMod (q*p))=0 := by
      constructor
      · intro h; exact add_right_cancel (h.trans (zero_add _).symm)
      · intro h; rw [h,zero_add]
    simp only [hh]
  have hp' : p-1+1=p := by omega
  have hwrap : g p=g 0 := by
    dsimp [g]; rw [axis_step_order (p:=p) (q:=q)]; simp
  have hs : (∑ l∈range p,g l)=∑ l∈range p,f l := by
    have hg := sum_range_succ' g (p-1)
    have hf := sum_range_succ f (p-1)
    rw [hp'] at hg hf
    simp_rw [hfg] at hg
    have hh := hfg (p-1)
    rw [hp',hwrap] at hh
    rw [hg,hf,← hh]
  rw [Fin.sum_univ_eq_sum_range (fun l:ℕ=>axisMask (x+l • (q:ZMod (q*p)))) p]
  change (∑ l∈range p,(f l-g l))=0
  rw [sum_sub_distrib,hs,sub_self]

private theorem axisMask_abs {p q:ℕ} (x:ZMod (q*p)) : |axisMask x|≤1 := by
  unfold axisMask
  split_ifs <;> norm_num

private theorem axisMask_support {p q:ℕ} (x:ZMod (q*p)) (h:axisMask x≠0) :
    x=0∨x=(q:ZMod (q*p)) := by
  by_contra hh
  push_neg at hh
  exact h (by simp [axisMask,hh.1,hh.2])

private theorem axis_q_ne_zero {p q:ℕ} [NeZero (q*p)] (hp:3≤p) (hq:0<q) :
    (q:ZMod (q*p))≠0 := by
  intro h
  have h' := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by nlinarith : q<q*p),ZMod.val_zero] at h'
  omega

private theorem axis_q_ne_neg {p q:ℕ} [NeZero (q*p)] (hp:3≤p) (hq:0<q) :
    (q:ZMod (q*p))≠ -(q:ZMod (q*p)) := by
  intro h
  have he : ((2*q:ℕ):ZMod (q*p))=0 := by push_cast; linear_combination h
  have h' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by nlinarith : 2*q<q*p),ZMod.val_zero] at h'
  omega

private theorem lower_pos (i:PrimeAxis n) : 0<primePowerLower i :=
  pow_pos (primeAxis_prime i).pos _

private theorem prime_ge_three (ho:Odd n) (i:PrimeAxis n) : (3:ℕ) ≤ i.val := by
  have hp:=primeAxis_prime i
  have hn : i.val≠2 := by
    intro h
    have hd:=primeAxis_dvd i
    rw [h] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have h2 : (2:ℕ) ≤ i.val := hp.two_le
  omega

def tensorMask (x:∀ i:PrimeAxis n,ZMod (primePowerLower i*i.val)) : ℤ :=
  ∏ i,axisMask (x i)

theorem tensorMask_fibre (x:∀ i:PrimeAxis n,ZMod (primePowerLower i*i.val)) (i:PrimeAxis n) :
    ∑ l:Fin i.val,tensorMask (Function.update x i (x i+(l:ℕ) • ((primePowerLower i:ℕ):ZMod (primePowerLower i*i.val))))=0 := by
  classical
  have h (l:Fin i.val) : tensorMask (Function.update x i (x i+(l:ℕ) • ((primePowerLower i:ℕ):ZMod (primePowerLower i*i.val))))=
      axisMask (x i+(l:ℕ) • ((primePowerLower i:ℕ):ZMod (primePowerLower i*i.val))) *
        ∏ j∈(univ:Finset (PrimeAxis n)).erase i,axisMask (x j) := by
    unfold tensorMask
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp_rw [h]
  rw [← sum_mul,axisMask_fibre (primeAxis_prime i).pos,zero_mul]

def rootMask (j:ZMod n) : ℤ := tensorMask (primePowerCoordinates j)

theorem rootMask_fibre (p:ℕ) (hp:p.Prime) (hd:p∣n) (j:ZMod n) :
    ∑ l:Fin p,rootMask (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0 := by
  obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
  subst p
  exact power_axis_label_fibre_zero primePowerAxis_dvd primeAxis_prime primePowerAxis_other_divides
    primePowerAxis_cofactor_unit tensorMask tensorMask_fibre i j

theorem rootMask_zero (ho:Odd n) : rootMask (0:ZMod n)=1 := by
  unfold rootMask tensorMask
  apply prod_eq_one
  intro i _
  change axisMask ((ZMod.castHom (primePowerAxis_dvd i) _) 0)=1
  rw [map_zero]
  simp [axisMask,Ne.symm (axis_q_ne_zero (prime_ge_three ho i) (lower_pos i))]

theorem rootMask_abs (j:ZMod n) : |rootMask j|≤1 := by
  unfold rootMask tensorMask
  rw [Finset.abs_prod]
  exact prod_le_one₀ (fun i _=>abs_nonneg _) (fun i _=>axisMask_abs _)

/-- Only the origin belongs to the support and its reflection. -/
theorem rootMask_overlap (ho:Odd n) (j:ZMod n) (h:rootMask j≠0) (h':rootMask (-j)≠0) :
    j=0 := by
  apply primePowerCoordinates_bijective.injective
  funext i
  have hi : axisMask (primePowerCoordinates j i)≠0 := by
    intro hz
    exact h (prod_eq_zero (mem_univ i) hz)
  have hi' : axisMask (primePowerCoordinates (-j) i)≠0 := by
    intro hz
    exact h' (prod_eq_zero (mem_univ i) hz)
  have he : primePowerCoordinates (-j) i= -primePowerCoordinates j i := by
    exact map_neg _ _
  rw [he] at hi'
  have hz : primePowerCoordinates j i=0 := by
    rcases axisMask_support _ hi with hh|hh
    · exact hh
    · rcases axisMask_support _ hi' with hk|hk
      · exact neg_eq_zero.mp hk
      · exact False.elim ((axis_q_ne_neg (prime_ge_three ho i) (lower_pos i)) (by rw [hh] at hk; exact hk.symm))
  change primePowerCoordinates j i=(ZMod.castHom (primePowerAxis_dvd i) _) 0
  rw [map_zero,hz]

/-- Integer readout of the real spectrum, equal to 2 at the zero mode
and bounded in modulus by one at every other mode. -/
def dLabel (j:ZMod n) : ℤ := rootMask j+rootMask (-j)

theorem dLabel_zero (ho:Odd n) : dLabel (0:ZMod n)=2 := by
  simp [dLabel,rootMask_zero ho]

theorem dLabel_bound (ho:Odd n) (j:ZMod n) (hj:j≠0) : |dLabel j|≤1 := by
  by_cases h:rootMask j=0
  · simpa [dLabel,h] using rootMask_abs (-j)
  · have h':rootMask (-j)=0 := by by_contra hh; exact hj (rootMask_overlap ho j h hh)
    simpa [dLabel,h'] using rootMask_abs j

theorem dLabel_sound (ho:Odd n) (hn:1<n) : sound lam (dLabel (n:=n)) := by
  intro w hw
  apply real_relation_all_orders hn w dLabel _
  · intro j; simp [dLabel,add_comm]
  · intro p hp hd j
    unfold dLabel
    rw [sum_add_distrib,rootMask_fibre p hp hd,zero_add]
    simp only [neg_add]
    -- Reversal of a prime fibre again has zero sum.
    have h := neg_shift_fibre_zero p (((n/p:ℕ):ZMod n)) rootMask
      (rootMask_fibre p hp hd) (-j)
    convert h using 1
    apply sum_congr rfl
    intro l _
    congr 1
    rw [sub_eq_add_neg]
  · intro j h; exact False.elim (odd_eigenvalue_ne_zero ho j h)
  · simp only [freq] at hw
    simp only [eigenvalue_real]
    exact_mod_cast hw

section Resonant
variable {F:Type} [AddCommGroup F]

/-- The extension of cycle labels to a square clock, retaining the
clock component rather than wrongly treating it as independent. -/
def squareTag (f:ZMod n→F) (one:F) (s:ℤ) (i:I n) : F :=
  liftTag f one i + (s*qtag i) • one

theorem squareTag_sound (f:ZMod n→F) (one:F) (s:ℤ)
    (hs:q n=(s:ℝ)) (hone:(2:ℤ) • one=f 0)
    (hd:Function.Injective (fun x:F=>(2:ℤ) • x)) (hf:sound lam f) :
    sound frequencies (squareTag f one s) := by
  classical
  intro w hw
  let v : ZMod n→ℤ := fun j=>if j=0 then s*tag qtag w else 0
  have hv : freq lam v = 2*(s:ℝ)*(tag qtag w:ℤ) := by
    simp only [freq,v,Int.cast_ite,Int.cast_mul,Int.cast_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,lam_zero]
    ring
  have hzero : freq lam (doubledWord w+v)=0 := by
    rw [freq_add,freq_doubled,hw,hs,hv]
    ring
  have ht := hf _ hzero
  have hvtag : tag f v = (s*tag qtag w) • f 0 := by
    simp only [tag,v,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]
  rw [tag_add,tag_doubled f one hone,hvtag,← hone] at ht
  have he : tag (squareTag f one s) w =
      tag (liftTag f one) w+(s*tag qtag w) • one := by
    have hh : (∑ i : I n,w i*(s*qtag i)) = s*(∑ i : I n,w i • qtag i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      change w i*(s*qtag i)=s*(w i*qtag i)
      ring
    simp only [tag,squareTag,smul_add,sum_add_distrib,smul_smul]
    rw [← sum_smul,hh]
  apply hd
  change (2:ℤ) • tag (squareTag f one s) w = (2:ℤ) • (0:F)
  rw [he,smul_add,smul_smul]
  simpa [smul_smul,mul_comm,mul_left_comm,mul_assoc] using ht

end Resonant

theorem square_integer_tag (ho:Odd n) (hn:1<n) (s:ℤ) (hs:q n=(s:ℝ)) :
    sound frequencies (squareTag (dLabel (n:=n)) (1:ℤ) s) :=
  squareTag_sound _ _ s hs (by rw [dLabel_zero ho]; norm_num)
    (by intro x y h; change (2:ℤ)*x=2*y at h; omega) (dLabel_sound ho hn)

#print axioms axisMask_fibre
#print axioms rootMask_overlap
#print axioms dLabel_sound
#print axioms dLabel_bound
#print axioms squareTag_sound
#print axioms square_integer_tag
end WheelSquareTag

