import WheelEvenMoments
import WheelNonsquareRoot
import WheelOddGridTrace
import CyclePilotPrimePowerCharacterUAM

noncomputable section
namespace WheelEvenGrid
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelOddFamilies WheelLabelLaw WheelRootTag WheelNonsquareRoot WheelOddGridTrace
open CyclePilotCharacterWindow CyclePilotPhaseCriterion
variable {m s:ℕ} [NeZero (2*m)] [NeZero s]

abbrev N := 2*m
abbrev J (s:ℕ) := ZMod (2*s) × Bool

def psi (h:ZMod (2*s)) : AddChar (ZMod (4*s)) ℂ :=
  AddChar.circleEquivComplex (CyclePilotPrimePowerCharacterUAM.scaledCircle (oddExp h))

theorem psi_apply (h:ZMod (2*s)) (x:ZMod (4*s)) : psi h x=ZMod.stdAddChar (oddExp h*x) := by
  change (ZMod.toCircle (x*oddExp h):ℂ)=_
  simpa only [mul_comm] using (ZMod.stdAddChar_apply (oddExp h*x)).symm

def atom (hn:1<2*m) (hq:sound frequencies (qtag (n:=2*m))) (f:ZMod (2*m)→ZMod (4*s))
    (hf:∀ p:ℕ,p.Prime→p∣2*m→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((2*m/p:ℕ):ZMod (2*m)))=0)
    (k:J s) : ClockPhase (2*m) :=
  legalAtom (rootTag f 0) (rootTag_nonsquare hn hq f hf) hq (by simp [rootTag]) (psi k.1) k.2

/-- Exact integer lag of the fair sign and odd character coset. No
square-root or complex transcendental arithmetic remains in the test. -/
def tag (f:ZMod (2*m)→ZMod (4*s)) (j:ZMod (2*m)) := f j+f (-j)
def lag (f:ZMod (2*m)→ZMod (4*s)) (d:ZMod (2*m)) : ℤ :=
  ∑ j:ZMod (2*m), if j=0∨j+d=0 then 0 else trace (tag f (j+d)-tag f j)

theorem mean_lag (hn:1<2*m) (hq:sound frequencies (qtag (n:=2*m))) (f:ZMod (2*m)→ZMod (4*s))
    (hf:∀ p:ℕ,p.Prime→p∣2*m→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((2*m/p:ℕ):ZMod (2*m)))=0)
    (d:ZMod (2*m)) (hd:d≠0) :
    ∑ k:J s,(1/(4*(s:ℂ)))*lags (atom hn hq f hf k).val ⟨d,hd⟩=(lag f d:ℂ) := by
  classical
  let g := rootTag f 0
  let z := fun k:J s => atom hn hq f hf k
  change (∑ k:J s,(1/(4*(s:ℂ)))*∑ j:ZMod (2*m),coefficients (z k).val (j+d)*starRingEnd ℂ (coefficients (z k).val j))=_
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  have hp (i j:ZMod (2*m)) (hij:i≠j) :
      ∑ k:J s,(1/(4*(s:ℂ)))*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)=
        if i=0∨j=0 then 0 else (trace (tag f i-tag f j):ℂ) := by
    by_cases hi:i=0
    · subst i
      have hj:j≠0 := Ne.symm hij
      simp only [J,Fintype.sum_prod_type,z,atom,legalAtom,Fintype.sum_bool,atom_nonzero _ _ _ _ hj]
      simp_rw [atom_zero_flip]
      simp only [true_or,ite_true]
      apply sum_eq_zero
      intro k _
      ring
    · by_cases hj:j=0
      · subst j
        simp only [J,Fintype.sum_prod_type,z,atom,legalAtom,Fintype.sum_bool,atom_nonzero _ _ _ _ hi]
        simp_rw [atom_zero_flip,map_neg]
        simp only [or_true,ite_true]
        apply sum_eq_zero
        intro k _
        ring
      · simp only [J,Fintype.sum_prod_type,z,atom,legalAtom,mul_assoc,atom_pair _ _ _ _ _ hi hj,
          Fintype.sum_bool,← two_mul,rootTag,r,hi,hj,ite_false,or_self,psi_apply,tag]
        have hs:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
        convert (odd_grid_mean (tag f i-tag f j)) using 1
        · apply sum_congr rfl
          intro h _
          simp only [tag]
          field_simp
          ring
        · simp [tag]
  have hdiff (j:ZMod (2*m)) : j+d≠j := fun he => hd (by linear_combination he)
  simp_rw [hp _ _ (hdiff _)]
  unfold lag
  push_cast
  apply sum_congr rfl
  intro j _
  by_cases hi:j+d=0 <;> by_cases hj:j=0 <;> simp [hi,hj]

#print axioms mean_lag
end WheelEvenGrid
