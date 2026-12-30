import CyclePilotRatioTuple
import CyclePilotWeightedReflection
import CyclePilotAxisLift

/-! Nonvanishing ratio masks, including the ternary axis, without any
finite-domain enumeration beyond the three-element field. -/
noncomputable section
namespace CyclePilotRatioCombine
open Finset CyclePilotRatioTuple CyclePilotTuple
variable {F : Type*} [Field F]

theorem ratio_reverse {X : Type*} (A B : X→F) (neg : X→X) (r : F)
    (hr0 : r≠0) (hneg : Function.Involutive neg) (x : X)
    (h : B (neg (neg x))=r*A (neg x) ∨ B (neg (neg x))=r⁻¹*A (neg x)) :
    A (neg x)=r*B x ∨ A (neg x)=r⁻¹*B x := by
  rw [hneg x] at h
  rcases h with h|h
  · right; rw [h]; field_simp [hr0]
  · left; rw [h]; field_simp [hr0]

theorem mask_nonzero {X : Type*} (o : X→Bool) (A B : X→F)
    (hA : ∀ x,A x≠0 ↔ o x=true) (hB : ∀ x,B x≠0 ↔ o x=false)
    (x : X) (a b : F) (ha : a≠0) (hb : b≠0) :
    a*A x+b*B x≠0 := by
  cases hx:o x
  · have hAz : A x=0 := by have h:=hA x; simp [hx] at h; exact h
    rw [hAz,mul_zero,zero_add]
    exact mul_ne_zero hb ((hB x).2 hx)
  · have hBz : B x=0 := by have h:=hB x; simp [hx] at h; exact h
    rw [hBz,mul_zero,add_zero]
    exact mul_ne_zero ha ((hA x).2 hx)

theorem ratio_combine {X : Type*} (o : X→Bool) (A B : X→F)
    (neg : X→X) (z : X) (hn : Function.Involutive neg) (hz : neg z=z) (r : F)
    (hr0 : r≠0) (hA : ∀ x,A x≠0 ↔ o x=true) (hB : ∀ x,B x≠0 ↔ o x=false)
    (ho : ∀ x,x≠z → o (neg x)= !(o x))
    (hR : ∀ x,x≠z → B (neg x)=r*A x ∨ B (neg x)=r⁻¹*A x) (x : X)
    (hx : x≠z) (a b : F) :
    b*A (neg x)+a*B (neg x)=r*(a*A x+b*B x) ∨
    b*A (neg x)+a*B (neg x)=r⁻¹*(a*A x+b*B x) := by
  cases hx': o x
  · have hAz : A x=0 := by have h:=hA x; simp [hx'] at h; exact h
    have hBz : B (neg x)=0 := by have h:=hB (neg x); simp [ho x hx,hx'] at h; exact h
    simp only [hAz,hBz,mul_zero,zero_add,add_zero]
    have hxn : neg x≠z := fun h=>hx (by rw [← hn x,h,hz])
    rcases ratio_reverse A B neg r hr0 hn x (hR (neg x) hxn) with h|h
    · left; rw [h]; ring
    · right; rw [h]; ring
  · have hBz : B x=0 := by have h:=hB x; simp [hx'] at h; exact h
    have hAz : A (neg x)=0 := by have h:=hA (neg x); simp [ho x hx,hx'] at h; exact h
    simp only [hAz,hBz,mul_zero,zero_add,add_zero]
    rcases hR x hx with h|h
    · left; rw [h]; ring
    · right; rw [h]; ring

theorem ratio_full (ps : List PrimeNat) (hp : ∀ p∈ps,5≤p.val)
    (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ C : Tuple ps→F, C (zero ps)=1 ∧ Harmonic ps C ∧ (∀ x,C x≠0) ∧
      ∀ x,x≠zero ps → C (neg ps x)=r*C x ∨ C (neg ps x)=r⁻¹*C x := by
  obtain ⟨o,A,B,ho0,hA0,ho,hA,hB,hAs,hBs,hR⟩ := ratio_masks ps hp r hr0 hr1 hrn
  let C : Tuple ps→F := fun x=>1*A x+1*B x
  have hB0 : B (zero ps)=0 := by have h:=hB (zero ps); simp [ho0] at h; exact h
  refine ⟨C,by simp [C,hA0,hB0],harmonic_linear ps A B hAs hBs 1 1,?_,?_⟩
  · intro x
    exact mask_nonzero o A B hA hB x 1 1 one_ne_zero one_ne_zero
  · intro x hx
    exact ratio_combine o A B (neg ps) (zero ps) (CyclePilotTuple.neg_neg ps) (CyclePilotTuple.neg_zero ps) r hr0 hA hB ho hR x hx 1 1

def alpha (r : F) (a : ZMod 3) : F := if a=0 then -(1+r) else if a=1 then 1 else r

theorem alpha_nonzero (r : F) (hr0 : r≠0) (hrn : r≠-1) (a : ZMod 3) : alpha r a≠0 := by
  have hsum : 1+r≠0 := by intro h; apply hrn; linear_combination h
  unfold alpha
  split_ifs
  · exact neg_ne_zero.mpr hsum
  · exact one_ne_zero
  · exact hr0

theorem alpha_sum (r : F) : ∑ a : ZMod 3,alpha r a=0 := by
  rw [← Equiv.sum_comp (CyclePilotAxis.finResidue 3)]
  rw [Fin.sum_univ_three]
  change alpha r (0:ZMod 3)+alpha r 1+alpha r 2=0
  simp only [alpha, ite_true, show (1:ZMod 3)≠0 by decide,
    show (2:ZMod 3)≠0 by decide,show (2:ZMod 3)≠1 by decide, ite_false]
  ring

theorem alpha_reflect (r : F) (hr0 : r≠0) (a : ZMod 3) (ha : a≠0) :
    alpha r (-a)=r*alpha r a ∨ alpha r (-a)=r⁻¹*alpha r a := by
  fin_cases a
  · exact False.elim (ha rfl)
  · left
    change alpha r (-(1:ZMod 3))=r*alpha r 1
    rw [show (-(1:ZMod 3))=2 by decide]
    simp only [alpha, show (1:ZMod 3)≠0 by decide,show (2:ZMod 3)≠0 by decide,
      show (2:ZMod 3)≠1 by decide, ite_false, ite_true,mul_one]
  · right
    change alpha r (-(2:ZMod 3))=r⁻¹*alpha r 2
    rw [show (-(2:ZMod 3))=1 by decide]
    simp only [alpha, show (1:ZMod 3)≠0 by decide,show (2:ZMod 3)≠0 by decide,
      show (2:ZMod 3)≠1 by decide, ite_false, ite_true,inv_mul_cancel₀ hr0]

theorem ratio_ternary (ps : List PrimeNat) (hp : ∀ p∈ps,5≤p.val)
    (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ C : Tuple (⟨3,Nat.prime_three⟩::ps)→F,
      Harmonic (⟨3,Nat.prime_three⟩::ps) C ∧ (∀ x,C x≠0) ∧
      ∀ x,x≠zero (⟨3,Nat.prime_three⟩::ps) →
        C (neg (⟨3,Nat.prime_three⟩::ps) x)=r*C x ∨ C (neg (⟨3,Nat.prime_three⟩::ps) x)=r⁻¹*C x := by
  obtain ⟨o,A,B,ho0,hA0,ho,hA,hB,hAs,hBs,hR⟩ := ratio_masks ps hp r hr0 hr1 hrn
  let C : Tuple (⟨3,Nat.prime_three⟩::ps)→F := fun x=>alpha r x.1*A x.2+alpha r (-x.1)*B x.2
  refine ⟨C,⟨?_,?_⟩,?_,?_⟩
  · intro t
    dsimp [C]
    have he : (∑ i : ZMod 3,alpha r (-i))=∑ i,alpha r i := Equiv.sum_comp (Equiv.neg (ZMod 3)) (alpha r)
    rw [sum_add_distrib,← sum_mul,← sum_mul,he,alpha_sum,zero_mul,zero_mul,add_zero]
  · intro a
    exact harmonic_linear ps A B hAs hBs (alpha r a) (alpha r (-a))
  · intro x
    exact mask_nonzero o A B hA hB x.2 _ _ (alpha_nonzero r hr0 hrn _) (alpha_nonzero r hr0 hrn _)
  · intro x hx
    rcases x with ⟨a,t⟩
    change alpha r (-a)*A (neg ps t)+alpha r (-(-a))*B (neg ps t)=r*(alpha r a*A t+alpha r (-a)*B t) ∨
      alpha r (-a)*A (neg ps t)+alpha r (-(-a))*B (neg ps t)=r⁻¹*(alpha r a*A t+alpha r (-a)*B t)
    rw [_root_.neg_neg]
    by_cases ht:t=zero ps
    · subst t
      have ha : a≠0 := fun h=>hx (by subst a; rfl)
      have hB0 : B (zero ps)=0 := by have h:=hB (zero ps); simp [ho0] at h; exact h
      simp only [CyclePilotTuple.neg_zero,hA0,hB0,mul_one,mul_zero,add_zero]
      exact alpha_reflect r hr0 a ha
    · exact ratio_combine o A B (neg ps) (zero ps) (neg_neg ps) (neg_zero ps) r hr0 hA hB ho hR t ht _ _

#print axioms ratio_reverse
#print axioms mask_nonzero
#print axioms ratio_combine
#print axioms ratio_full
#print axioms alpha_nonzero
#print axioms alpha_sum
#print axioms alpha_reflect
#print axioms ratio_ternary
end CyclePilotRatioCombine
