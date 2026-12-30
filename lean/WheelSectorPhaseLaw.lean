import WheelSectorCharacters
import WheelClockBias

noncomputable section
namespace WheelSectorPhaseLaw
set_option maxHeartbeats 1500000
open scoped BigOperators
open Finset AddChar CyclePilotCharacterWindow WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelLabelLaw WheelSectorCharacters WheelClockBias CyclePilotCorrelatedCategories
variable {n:ℕ} [NeZero n] {A B:Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B] [AddCommGroup B]

abbrev K (A B:Type) [AddCommGroup A] [AddCommGroup B] := J A B × Bool

def chi (j:J A B) := prodChar j.2.1 j.2.2

def atomP (g:I n→A×B) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n))) (hg0:g (.inl ())=0) (k:K A B) : ClockPhase n :=
  legalAtom g hg hq hg0 (chi k.1) k.2

def weight (g:I n→A×B) (P:Bool→Bool→ℝ) (x:ℝ) (k:K A B) : ℝ :=
  w P k.1 * sw (n:=n) x (chi k.1 (g (p n))) k.2

theorem weight_nonneg (hA:1<Fintype.card A) (hB:1<Fintype.card B) (g:I n→A×B) (P:Bool→Bool→ℝ) (hP:∀ s t,0≤P s t)
    (x:ℝ) (hx:0≤x) (hq:0≤q n) (hsmall:x*q n≤1) (k:K A B) : 0≤weight g P x k := by
  apply mul_nonneg (w_nonneg hA hB P hP _)
  apply sw_nonneg _ hx hq hsmall
  change ‖((AddChar.circleEquivComplex.symm (chi k.1)) (g (p n)):ℂ)‖=1
  exact Circle.norm_coe _

theorem weight_mass (hA:1<Fintype.card A) (hB:1<Fintype.card B) (g:I n→A×B) (P:Bool→Bool→ℝ) (hP:∑ s:Bool,∑ t:Bool,P s t=1) (x:ℝ) :
    ∑ k:K A B,weight g P x k=1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,← mul_sum,sw_sum,mul_one]
  exact w_mass hA hB P hP

def coherence (c d:ℝ) (a:A×B) : ℝ := if a.1=0 then (if a.2=0 then 1 else c) else (if a.2=0 then c else d)

theorem expectedChar (hA:1<Fintype.card A) (hB:1<Fintype.card B) (c d:ℝ) (a:A×B) :
    ∑ j:J A B,(w (mass (Fintype.card A) (Fintype.card B) c d) j:ℂ)*chi j a=(coherence c d a:ℂ) := by
  have hAr:(1:ℝ)<Fintype.card A := by exact_mod_cast hA
  have hBr:(1:ℝ)<Fintype.card B := by exact_mod_cast hB
  unfold chi
  rw [joint_mean hA hB]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
  rw [mass_moment _ _ _ _ hAr hBr]
  by_cases h1:a.1=0 <;> by_cases h2:a.2=0 <;> simp [coherence,h1,h2]

/-- Character category and tilt distribution: all nonconstant moments
are the two-sector coherence function. -/
theorem moment_nonzero (hA:1<Fintype.card A) (hB:1<Fintype.card B) (g:I n→A×B) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n))) (hg0:g (.inl ())=0)
    (c d x:ℝ) (i j:ZMod n) (hi:i≠0) (hj:j≠0) :
    ∑ k:K A B,(weight g (mass (Fintype.card A) (Fintype.card B) c d) x k:ℂ)*coefficients (atomP g hg hq hg0 k).val i*starRingEnd ℂ (coefficients (atomP g hg hq hg0 k).val j)=
    (coherence c d (g (r i)-g (r j)):ℂ) := by
  rw [Fintype.sum_prod_type]
  have he (j0:J A B) : (∑ b:Bool,(weight g (mass (Fintype.card A) (Fintype.card B) c d) x (j0,b):ℂ)*coefficients (atomP g hg hq hg0 (j0,b)).val i*starRingEnd ℂ (coefficients (atomP g hg hq hg0 (j0,b)).val j))=
      (w (mass (Fintype.card A) (Fintype.card B) c d) j0:ℂ)*chi j0 (g (r i)-g (r j)) := by
    simp only [weight,atomP,legalAtom,Complex.ofReal_mul,mul_assoc,← mul_sum]
    congr 1
    simpa only [mul_assoc] using bias_nonzero_pair g (chi j0) x i j hi hj
  simp_rw [he]
  exact expectedChar hA hB c d _

/-- The two punctured terms are exactly the difference between two
category means, even for the zero eigenvalue lag. -/
theorem moment_hub (hA:1<Fintype.card A) (hB:1<Fintype.card B) (g:I n→A×B) (hg:sound frequencies g) (hq:sound frequencies (qtag (n:=n))) (hg0:g (.inl ())=0)
    (c d x:ℝ) (j:ZMod n) (hj:j≠0) (hh:g (p n)=g (r (0:ZMod n))) (hr:g (r (-j))=g (r j)) (hqn:q n≠0) :
    ∑ k:K A B,(weight g (mass (Fintype.card A) (Fintype.card B) c d) x k:ℂ)*
    (coefficients (atomP g hg hq hg0 k).val j*starRingEnd ℂ (coefficients (atomP g hg hq hg0 k).val 0)+
      coefficients (atomP g hg hq hg0 k).val 0*starRingEnd ℂ (coefficients (atomP g hg hq hg0 k).val (-j))) =
      (x*(coherence c d (g (r j)-2 • g (p n))-coherence c d (g (r j))):ℂ) := by
  rw [Fintype.sum_prod_type]
  have he (j0:J A B) : (∑ b:Bool,(weight g (mass (Fintype.card A) (Fintype.card B) c d) x (j0,b):ℂ)*
      (coefficients (atomP g hg hq hg0 (j0,b)).val j*starRingEnd ℂ (coefficients (atomP g hg hq hg0 (j0,b)).val 0)+
      coefficients (atomP g hg hq hg0 (j0,b)).val 0*starRingEnd ℂ (coefficients (atomP g hg hq hg0 (j0,b)).val (-j))))=
      (w (mass (Fintype.card A) (Fintype.card B) c d) j0:ℂ)*(x*((chi j0 (g (r j)-2 • g (p n))).re-(chi j0 (g (r j))).re):ℂ) := by
    simp only [weight,atomP,legalAtom,Complex.ofReal_mul,mul_assoc,← mul_sum]
    congr 1
    exact bias_hub_pair g (chi j0) x j hj hh hr hqn
  simp_rw [he]
  let P := mass (Fintype.card A) (Fintype.card B) c d
  change (∑ k:J A B,(w P k:ℂ)*((x:ℂ)*(((chi k (g (r j)-2 • g (p n))).re:ℂ)-((chi k (g (r j))).re:ℂ))))=_
  have hmean (a:A×B) : ∑ k:J A B,w P k*(chi k a).re=coherence c d a := by
    have h := congrArg Complex.re (expectedChar hA hB c d a)
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,P] using h
  have he' : (∑ k:J A B,(w P k:ℂ)*((x:ℂ)*(((chi k (g (r j)-2 • g (p n))).re:ℂ)-((chi k (g (r j))).re:ℂ)))) =
      (x:ℂ)*Complex.ofReal (∑ k:J A B,(w P k*(chi k (g (r j)-2 • g (p n))).re-w P k*(chi k (g (r j))).re)) := by
    rw [Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    push_cast
    ring
  rw [he',sum_sub_distrib,hmean,hmean]
  push_cast <;> rfl

#print axioms weight_mass
#print axioms moment_nonzero
#print axioms moment_hub
end WheelSectorPhaseLaw
