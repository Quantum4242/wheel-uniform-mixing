import WheelLabelLaw
import CyclePilotRealIff
import CyclePilotAllLargeOdd

noncomputable section
namespace WheelCycleLift
open Finset CyclePilotCharacterWindow WheelPhaseLaw WheelOddReference WheelLabelLaw
open CyclePilotCorrelation
variable {n : ℕ} [NeZero n]
variable {F : Type} [AddCommGroup F]

def liftTag (f:ZMod n→F) (one:F) : I n→F
  | .inl _ => 0
  | .inr (.inl _) => one
  | .inr (.inr k) => if k=0 then one else f k

def doubledWord (w : I n→ℤ) (k:ZMod n) : ℤ :=
  if k=0 then w (p n)+w (r 0) else 2*w (r k)

theorem lam_zero : lam (0:ZMod n)=2 := by
  norm_num [lam,CyclePilotFourier.eigenvalue]

theorem tag_q_formula (w:I n→ℤ) : tag qtag w=w (.inl ())+w (p n)-w (r 0) := by
  simp only [tag,Fintype.sum_sum_type,Fintype.sum_unique,qtag,zsmul_eq_mul,mul_one]
  simp_rw [mul_ite,mul_neg,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  change w (.inl ()) + (w (p n) + -w (r 0)) = _
  ring

theorem freq_doubled (w:I n→ℤ) :
    freq lam (doubledWord w) =
      2*freq frequencies w - 2*q n*((tag qtag w : ℤ):ℝ) := by
  rw [tag_q_formula]
  simp only [freq,Fintype.sum_sum_type,Fintype.sum_unique,frequencies]
  rw [show ∑ k : ZMod n, (doubledWord w k:ℝ)*lam k =
    ∑ k : ZMod n, (2*(w (r k):ℝ)*lam k +
      if k=0 then 2*((w (p n):ℝ)-(w (r 0):ℝ)) else 0) by
      apply sum_congr rfl
      intro k _
      by_cases hk:k=0
      · subst k; simp [doubledWord,lam_zero]; ring
      · simp [doubledWord,hk]]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  have he : ∑ k : ZMod n, (w (r k):ℝ)*(if k=0 then 1-q n else lam k) =
      ∑ k : ZMod n, ((w (r k):ℝ)*lam k +
        if k=0 then (w (r 0):ℝ)*(-1-q n) else 0) := by
    apply sum_congr rfl
    intro k _
    by_cases hk:k=0
    · subst k; simp [lam_zero]; ring
    · simp [hk]
  change _ = 2*((w (.inl ()):ℝ)*q n+
    ((w (p n):ℝ)*(1+q n)+∑ k:ZMod n,(w (r k):ℝ)*(if k=0 then 1-q n else lam k))) -
      2*q n*((w (.inl ()) + w (p n)-w (r 0):ℤ):ℝ)
  rw [he,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  push_cast
  simp_rw [mul_assoc]
  rw [← mul_sum]
  ring

theorem tag_doubled (f:ZMod n→F) (one:F) (hone : (2:ℤ) • one=f 0)
    (w:I n→ℤ) : tag f (doubledWord w)=(2:ℤ) • tag (liftTag f one) w := by
  have he : tag f (doubledWord w) =
      ∑ k:ZMod n, ((2:ℤ) • (w (r k) • (if k=0 then one else f k)) +
        if k=0 then (2:ℤ) • (w (p n) • one) else 0) := by
    unfold tag
    apply sum_congr rfl
    intro k _
    by_cases hk:k=0
    · subst k
      simp only [doubledWord,ite_true,← hone,add_zsmul,smul_comm (w (p n)) (2:ℤ),
        smul_comm (w (r 0)) (2:ℤ)]
      abel
    · simp [doubledWord,hk,mul_zsmul]
  rw [he,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← smul_sum]
  simp only [tag,Fintype.sum_sum_type,Fintype.sum_unique,liftTag,smul_zero,zero_add,smul_add,p,r]
  abel

/-- Exact spectral-label transfer from the ordinary cycle to the wheel.
Only clock-tag legality and doubling injectivity are additional
arithmetic conditions; no wheel-specific cyclotomic relation proof. -/
theorem lift_sound (f:ZMod n→F) (one:F) (hone : (2:ℤ) • one=f 0)
    (hd : Function.Injective (fun x:F => (2:ℤ) • x))
    (hf : sound lam f) (hq : sound frequencies (qtag (n:=n))) :
    sound frequencies (liftTag f one) := by
  intro w hw
  have he := freq_doubled w
  rw [hw,hq w hw] at he
  simp at he
  have hh := hf _ he
  rw [tag_doubled f one hone w] at hh
  apply hd
  simpa using hh

theorem odd_wheel_from_cycle_labels [Fintype F] [DecidableEq F]
    (hodd:Odd n) (hn:9≤n) (B:ℝ) (hB:0≤B)
    (f:ZMod n→F) (one:F) (hone : (2:ℤ) • one=f 0)
    (hd : Function.Injective (fun x:F => (2:ℤ) • x))
    (hf : sound lam f) (hq : sound frequencies (qtag (n:=n)))
    (hsep : ∀ i j : ZMod n,i≠0 → j≠0 → i≠j → i≠-j → f i≠f j)
    (hm:1<Fintype.card F) (hmn:Fintype.card F<n-2) :
    ∃ (K : Type) (_ : Fintype K) (t w:K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  apply odd_wheel_from_labels hodd hn B hB (liftTag f one) (lift_sound f one hone hd hf hq) hq rfl _ hm hmn
  intro i j hi hj hij hij'
  simpa [liftTag,r,hi,hj] using hsep i j hi hj hij hij'

theorem odd_card_double [Fintype F] (ho : Odd (Fintype.card F)) :
    Function.Injective (fun x:F => (2:ℤ) • x) := by
  obtain ⟨k,hk⟩ := ho
  intro x y h
  change (2:ℤ) • x = (2:ℤ) • y at h
  have hz : (2:ℕ) • (x-y)=0 := by
    rw [← natCast_zsmul]; change (2:ℤ) • (x-y)=0
    rw [smul_sub,h,sub_self]
  have hc : Fintype.card F • (x-y)=0 := card_nsmul_eq_zero
  rw [hk,add_nsmul,mul_comm 2 k,mul_smul,hz,smul_zero,one_nsmul,zero_add] at hc
  exact sub_eq_zero.mp hc

theorem odd_card_half [Fintype F] (ho : Odd (Fintype.card F)) (x:F) :
    ∃ y:F,(2:ℤ) • y=x := by
  obtain ⟨k,hk⟩ := ho
  refine ⟨(k+1) • x,?_⟩
  rw [show (2:ℤ) = ((2:ℕ):ℤ) by norm_num,natCast_zsmul]
  rw [← mul_smul,show 2*(k+1)=Fintype.card F+1 by omega,add_nsmul,card_nsmul_eq_zero,one_nsmul,zero_add]

open CyclePilotAxis CyclePilotProjection

/-- Reuses the existing squarefree prime-axis spectral certificate
verbatim. Only the strengthened label-size budget, odd label cardinality
and independent clock tag are required from the wheel arithmetic. -/
theorem odd_squarefree_from_axes [Fintype F] [DecidableEq F]
    (ho:Odd n) (hn:9≤n) (hsq:Squarefree n) (B:ℝ) (hB:0≤B)
    (g : (∀ i : PrimeAxis n, ZMod i.val) → F)
    (hs : ∀ x, g (fun i => -x i)=g x)
    (hG : ∀ x i, ∑ y : ZMod i.val, g (Function.update x i y)=0)
    (hi : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i))
    (hF : Odd (Fintype.card F)) (hm:1<Fintype.card F) (hmn:Fintype.card F<n-2)
    (hq : sound frequencies (qtag (n:=n))) :
    ∃ (K : Type) (_ : Fintype K) (t w:K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  obtain ⟨hr,hinj⟩ := odd_squarefree_axis_certificate (by omega : 1<n) ho hsq g hs hG hi
  let f := fun j:ZMod n=>g (primeCoordinates j)
  obtain ⟨one,hone⟩ := odd_card_half hF (f 0)
  have hf : sound lam f := by
    intro w hw
    apply hr w
    simp only [freq] at hw
    simp only [eigenvalue_real]
    exact_mod_cast hw
  apply odd_wheel_from_cycle_labels ho hn B hB f one hone (odd_card_double hF) hf hq _ hm hmn
  intro i j _ _ hij hij' he
  exact (hinj i j he).elim (fun h=>hij h.symm) (fun h=>hij' (by rw [h,neg_neg]))

#print axioms freq_doubled
#print axioms tag_doubled
#print axioms lift_sound
#print axioms odd_wheel_from_cycle_labels
#print axioms odd_squarefree_from_axes
end WheelCycleLift

