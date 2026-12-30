import CyclePilotTwiceOddCoordinates
import CyclePilotHaarReadout
import CyclePilotGeneralPairPhaseReadout

noncomputable section
set_option maxHeartbeats 1000000
namespace CyclePilotTwiceOddPhase
open scoped BigOperators
open Finset CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotHaarReadout
open CyclePilotDoubleOddSpectrum CyclePilotTwiceOddCoordinates CyclePilotEvenGapCount
open CyclePilotOddGapCount CyclePilotCorrelation

private theorem signedFiber {I K A : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    [AddCommGroup A] (i : I→K) (s w : I→ℤ) (a : K→A) :
    (∑ j : K, (∑ x ∈ (Finset.univ : Finset I).filter (fun x=>i x=j),w x*s x) • a j) =
      ∑ x : I,w x • (s x • a (i x)) := by
  classical
  calc
    _ = ∑ j : K, ∑ x ∈ (Finset.univ : Finset I).filter (fun x=>i x=j),(w x*s x) • a (i x) := by
      apply sum_congr rfl
      intro j hj
      rw [Finset.sum_smul]
      apply sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x : I,(w x*s x) • a (i x) := Finset.sum_fiberwise _ i _
    _ = _ := by simp_rw [mul_zsmul]

theorem signed_sound {I K G : Type*} [Fintype I] [Fintype K] [DecidableEq K] [AddCommGroup G]
    (a : K→ℝ) (g : K→G) (h : sound a g) (i : I→K) (s : I→ℤ) :
    sound (fun x=>s x • a (i x)) (fun x=>s x • g (i x)) := by
  classical
  intro w hw
  let w' : K→ℤ := fun j => ∑ x ∈ (Finset.univ : Finset I).filter (fun x=>i x=j),w x*s x
  have hfreq : freq a w'=freq (fun x=>s x • a (i x)) w := by
    simpa only [freq,zsmul_eq_mul] using signedFiber i s w a
  have htag : tag g w'=tag (fun x=>s x • g (i x)) w := signedFiber i s w g
  rw [← htag]
  exact h w' (hfreq.trans hw)

variable {m : ℕ} [NeZero m] [NeZero (2*m)] {J : Type} [Fintype J]

def signedLabel (z : J→ZMod m→Circle) (x : ZMod (2*m)) : Additive (J→Circle) :=
  paritySign x • labels z (oddPart x)

def signedAtom (z : ZMod m→Circle) (x : ZMod (2*m)) : Circle :=
  if x.val%2=0 then z (oddPart x) else (z (oddPart x))⁻¹

theorem signedLabelSound (hm : Odd m) (z : J→ZMod m→Circle) (hz : ∀ j, legal lam (z j)) :
    sound (fun x : ZMod (2*m) => lam x) (signedLabel z) := by
  have h := signed_sound lam (labels z) (labels_sound lam z hz) oddPart paritySign
  change sound (fun x : ZMod (2*m) => lam x) (fun x => paritySign x • labels z (oddPart x))
  simpa only [← lam_signed hm] using h

def dPair (u v : Circle) : ℝ := ((u:ℂ)*(starRingEnd ℂ) (v:ℂ)).re
def sPair (u v : Circle) : ℝ := ((u:ℂ)*(v:ℂ)).re

theorem dPair_sym (u v : Circle) : dPair u v=dPair v u := by
  simp only [dPair,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem dPair_self (u : Circle) : dPair u u=1 := by
  rw [dPair,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one,Complex.one_re]

theorem char_pair (z : J→ZMod m→Circle) (j : J) (x y : ZMod (2*m)) :
    (ch (evalChar j) (signedLabel z x-signedLabel z y)).re =
      dPair (signedAtom (z j) x) (signedAtom (z j) y) := by
  unfold ch evalChar signedLabel signedAtom dPair paritySign labels
  by_cases hx:x.val%2=0 <;> by_cases hy:y.val%2=0 <;>
    simp [hx,hy,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]

theorem signedPair_shift (z : ZMod m→Circle) (hm : Odd m) (x d : ZMod (2*m)) :
    dPair (signedAtom z (x+d)) (signedAtom z x) =
      if d.val%2=0 then dPair (z (oddPart x+oddPart d)) (z (oddPart x)) else
      sPair (z (oddPart x+oddPart d)) (z (oddPart x)) := by
  have he := parity_preserved_iff x d
  rw [signedAtom,signedAtom,oddPart_add hm]
  by_cases hx:x.val%2=0
  · by_cases hd:d.val%2=0
    · have hh : (x+d).val%2=0 := (he.mpr hd).trans hx
      simp [hx,hd,hh]
    · have hh : (x+d).val%2≠0 := by intro hh; exact hd (he.mp (hh.trans hx.symm))
      simp only [hx,hd,hh,ite_true,ite_false,dPair,sPair,Circle.coe_inv_eq_conj,
        Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
  · by_cases hd:d.val%2=0
    · have hh : (x+d).val%2≠0 := by rw [he.mpr hd]; exact hx
      simp only [hx,hd,hh,ite_true,ite_false,dPair,Circle.coe_inv_eq_conj,
        Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    · have hh : (x+d).val%2=0 := by
        have hne := fun h=>hd (he.mp h)
        omega
      simp only [hx,hd,hh,ite_true,ite_false,dPair,sPair,Circle.coe_inv_eq_conj,
        Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring

theorem sum_oddPart (hm : Odd m) (f : ZMod m→ℝ) :
    ∑ x : ZMod (2*m), f (oddPart x) = 2*∑ x : ZMod m, f x := by
  calc
    _ = ∑ p : ZMod 2 × ZMod m,f p.2 := by
      simpa only [coord_apply] using (coord hm).sum_comp (fun p=>f p.2)
    _ = _ := by simp [Fintype.sum_prod_type,ZMod.card]

def diffRow (z : ZMod m→Circle) (h : ZMod m) := ∑ x,dPair (z (x+h)) (z x)
def sumRow (z : ZMod m→Circle) (h : ZMod m) := ∑ x,sPair (z (x+h)) (z x)

theorem signedRow (z : ZMod m→Circle) (hm : Odd m) (d : ZMod (2*m)) :
    ∑ x : ZMod (2*m), dPair (signedAtom z (x+d)) (signedAtom z x) =
      if d.val%2=0 then 2*diffRow z (oddPart d) else 2*sumRow z (oddPart d) := by
  simp_rw [signedPair_shift z hm]
  by_cases hd:d.val%2=0
  · simp only [hd,ite_true,diffRow]
    exact sum_oddPart hm (fun x=>dPair (z (x+oddPart d)) (z x))
  · simp only [hd,ite_false,sumRow]
    exact sum_oddPart hm (fun x=>sPair (z (x+oddPart d)) (z x))

#print axioms signed_sound
#print axioms signedLabelSound
#print axioms char_pair
#print axioms signedPair_shift
#print axioms signedRow
end CyclePilotTwiceOddPhase
