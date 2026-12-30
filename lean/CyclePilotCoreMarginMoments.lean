import CyclePilotCoreMarginLaw

noncomputable section
set_option maxHeartbeats 1500000
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate AddChar
open scoped ComplexConjugate
variable {N Q : ℕ} [NeZero N] [NeZero Q]
variable {J C : Type} [Fintype J] [Fintype C]

theorem phaseDiffChar (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (a : TwirlIndex N J C) (x y : ZMod N) :
    (twirlPhase s t a x:ℂ)*conj (twirlPhase s t a y:ℂ)=
      ZMod.stdAddChar (s a.2.2*(t a.1 ((a.2.1:ZMod N)*x)-t a.1 ((a.2.1:ZMod N)*y))) := by
  unfold twirlPhase twirlTag
  rw [← Circle.coe_inv_eq_conj,← map_neg_eq_inv,← Circle.coe_mul,← map_add_eq_mul]
  rw [← mul_neg,← mul_add,← sub_eq_add_neg]
  rfl

theorem phaseSumChar (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (a : TwirlIndex N J C) (x y : ZMod N) :
    (twirlPhase s t a x:ℂ)*(twirlPhase s t a y:ℂ)=
      ZMod.stdAddChar (s a.2.2*(t a.1 ((a.2.1:ZMod N)*x)+t a.1 ((a.2.1:ZMod N)*y))) := by
  unfold twirlPhase twirlTag
  rw [← Circle.coe_mul,← map_add_eq_mul,mul_add]
  rfl

/-- Scalar and index averaging bridge; it uses only a finite exact
scalar-character kernel identity. Both difference and sum kernels are covered. -/
theorem twirl_raw (s : C→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (k : ZMod Q→ZMod Q→ZMod Q) (K : ZMod Q→ZMod Q→ℤ) (scale : ℤ)
    (hspec : ∀ x y,∑ c,ZMod.stdAddChar (s c*k x y) =
      (Fintype.card C:ℂ)*(K x y:ℂ)/(scale:ℂ)) (h : ZMod N) :
    (∑ a : J,∑ u : UnitIndex N,∑ c : C,(W a:ℂ)*
      ∑ j,ZMod.stdAddChar (s c*k (t a ((u:ZMod N)*(j+h))) (t a ((u:ZMod N)*j)))) =
      (Fintype.card C:ℂ)/(scale:ℂ)*(orbitSum (weightedRow K t W) h:ℂ) := by
  rw [orbitSum_weighted]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [← mul_sum,sum_comm]
  simp_rw [hspec]
  unfold kernelRow
  push_cast
  have he (j : ZMod N) : (Fintype.card C:ℂ)*
      (K (t a ((u:ZMod N)*(j+h))) (t a ((u:ZMod N)*j)):ℂ)/(scale:ℂ)=
      (Fintype.card C:ℂ)/(scale:ℂ)*
      (K (t a ((u:ZMod N)*(j+h))) (t a ((u:ZMod N)*j)):ℂ) := by ring
  simp_rw [he,← mul_sum]
  ring

theorem twirl_diff [Nonempty C] (s : C→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (L scale : ℤ) (hL : 0<L) (hscale : 0<scale)
    (K : ZMod Q→ZMod Q→ℤ)
    (hspec : ∀ x y,∑ c,ZMod.stdAddChar (s c*(x-y)) =
      (Fintype.card C:ℂ)*(K x y:ℂ)/(scale:ℂ)) (h : ZMod N) :
    (∑ a : TwirlIndex N J C,(twirlWeight W L a:ℂ)*
      ∑ j,(twirlPhase s t a (j+h):ℂ)*conj (twirlPhase s t a j:ℂ)) =
      (orbitSum (weightedRow K t W) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ)) := by
  rw [twirl_expectation]
  simp_rw [phaseDiffChar]
  rw [twirl_raw s t W (fun x y=>x-y) K scale hspec]
  have hU : (Fintype.card (UnitIndex N):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hC : (Fintype.card C:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hs : (scale:ℂ)≠0 := by exact_mod_cast hscale.ne'
  field_simp

theorem twirl_sum [Nonempty C] (s : C→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (L scale : ℤ) (hL : 0<L) (hscale : 0<scale)
    (K : ZMod Q→ZMod Q→ℤ)
    (hspec : ∀ x y,∑ c,ZMod.stdAddChar (s c*(x+y)) =
      (Fintype.card C:ℂ)*(K x y:ℂ)/(scale:ℂ)) (h : ZMod N) :
    (∑ a : TwirlIndex N J C,(twirlWeight W L a:ℂ)*
      ∑ j,(twirlPhase s t a (j+h):ℂ)*(twirlPhase s t a j:ℂ)) =
      (orbitSum (weightedRow K t W) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ)) := by
  rw [twirl_expectation]
  simp_rw [phaseSumChar]
  rw [twirl_raw s t W (fun x y=>x+y) K scale hspec]
  have hU : (Fintype.card (UnitIndex N):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hC : (Fintype.card C:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hs : (scale:ℂ)≠0 := by exact_mod_cast hscale.ne'
  field_simp

def marginalWeight (s : C→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ) (r : ZMod Q) : ℤ :=
  ∑ a,∑ c,if s c*t a ((N/3:ℕ):ZMod N)=r then W a else 0

theorem marginal_partition (s : C→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (f : ZMod Q→ℂ) :
    (∑ a,∑ c,(W a:ℂ)*f (s c*t a ((N/3:ℕ):ZMod N))) =
      ∑ r,(marginalWeight s t W r:ℂ)*f r := by
  unfold marginalWeight
  push_cast
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  simp only [ite_mul,zero_mul]
  simp

theorem root_power_sum (k : ℤ) (hk : ¬(Q:ℤ)∣k) :
    ∑ r : ZMod Q,((ZMod.toCircle r ^ k : Circle):ℂ)=0 := by
  have hn : (k:ZMod Q)≠0 := fun h=>hk ((CharP.intCast_eq_zero_iff (ZMod Q) Q k).mp h)
  have hh := CyclePilotProductCharacters.full_sum (CyclePilotProductCharacters.cyclicChar Q)
    (CyclePilotProductCharacters.cyclicChar_sym Q) (CyclePilotProductCharacters.cyclicChar_sep Q) (k:ZMod Q) hn
  change (∑ a : ZMod Q,(ZMod.toCircle (a*(k:ZMod Q)):ℂ))=0 at hh
  simp_rw [← map_zsmul_eq_zpow,zsmul_eq_mul]
  simpa only [mul_comm] using hh

theorem twirl_marginal (hd : 3∣N) (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (W : J→ℤ) (L : ℤ) (hs : ∀ a j,t a (-j)=t a j)
    (hmarg : ∀ r : ZMod Q,(Q:ℤ)*marginalWeight s t W r = (Fintype.card C:ℤ)*L)
    (k : ℤ) (hk : ¬(Q:ℤ)∣k) :
    (∑ a : TwirlIndex N J C,(twirlWeight W L a:ℂ)*
      ((twirlPhase s t a ((N/3:ℕ):ZMod N)^k : Circle):ℂ))=0 := by
  have hQ : (Q:ℂ)≠0 := by exact_mod_cast NeZero.ne Q
  have hp : (∑ a,∑ c,(W a:ℂ)*
      ((ZMod.toCircle (s c*t a ((N/3:ℕ):ZMod N))^k:Circle):ℂ))=0 := by
    rw [marginal_partition s t W (fun r=>((ZMod.toCircle r ^ k:Circle):ℂ))]
    have he (r : ZMod Q) : (marginalWeight s t W r:ℂ) =
        (Fintype.card C:ℂ)*(L:ℂ)/(Q:ℂ) := by
      apply (eq_div_iff hQ).2
      rw [mul_comm]
      exact_mod_cast hmarg r
    simp_rw [he,← mul_sum,root_power_sum k hk,mul_zero]
  rw [twirl_expectation]
  simp_rw [twirlPhase,twirl_third hd s t hs]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_sum,hp,mul_zero,zero_div]

#print axioms phaseDiffChar
#print axioms phaseSumChar
#print axioms twirl_raw
#print axioms twirl_diff
#print axioms twirl_sum
#print axioms marginal_partition
#print axioms root_power_sum
#print axioms twirl_marginal
end CyclePilotCoreMargin
