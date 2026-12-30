import WheelOddGridTrace

noncomputable section
namespace WheelSeedReadout
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelLabelLaw WheelCycleLift
open WheelRootTag WheelOddGridTrace WheelSquareAtom WheelOddFamilies
open CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotCorrelation
variable {n s:ℕ} [NeZero n] [NeZero s]

def phase (f:ZMod n→ZMod (4*s)) (h:ZMod (2*s)) : I n→Circle :=
  fun i=>ZMod.toCircle (oddExp h*rootTag f s i)

theorem phase_legal (hn:1<n) (hs:q n=(s:ℝ)) (f:ZMod n→ZMod (4*s))
    (hf:∀ p:ℕ,p.Prime→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0)
    (h:ZMod (2*s)) : legal frequencies (phase f h) := by
  have hh := rootTag_sound hn (s:ℤ) (by simpa using hs) f hf
  intro w hw
  have hv := hh w hw
  have he (i:I n) : phase f h i ^ w i =
      ZMod.toCircle (oddExp h*(w i • rootTag f s i)) := by
    rw [phase,← map_zsmul_eq_zpow]
    simp [zsmul_eq_mul,mul_left_comm]
  simp_rw [he]
  have hprod (S:Finset (I n)) : ∏ i∈S,ZMod.toCircle (oddExp h*(w i • rootTag f s i)) =
      ZMod.toCircle (oddExp h*∑ i∈S,w i • rootTag f s i) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp only [prod_insert hi,sum_insert hi,ih,mul_add,map_add_eq_mul]
  rw [hprod,show ∑ i,w i • rootTag f s i=0 from hv,mul_zero,map_zero_eq_one]

def atom (hn:1<n) (hs:q n=(s:ℝ)) (f:ZMod n→ZMod (4*s)) (h0:f 0=1)
    (hf:∀ p:ℕ,p.Prime→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0)
    (h:ZMod (2*s)) : ClockPhase n :=
  ⟨phase f h,phase_legal hn hs f hf h,by
    simp only [phase,rootTag,h0,zsmul_eq_mul,mul_one,Int.cast_natCast]
    exact odd_char_clock h⟩

/-- Readout in the common-phase frame of the upper hub eigenmode. -/
def vtag (f:ZMod n→ZMod (4*s)) (j:ZMod n) : ZMod (4*s) :=
  if j=0 then 0 else f j+f (-j)-(1+s:ℕ)

def coefWeight (j:ZMod n) : ℝ := if j=0 then 1/(s:ℝ) else 1

theorem relative_coeff (hs:q n=(s:ℝ)) (f:ZMod n→ZMod (4*s)) (h0:f 0=1)
    (h:ZMod (2*s)) (j:ZMod n) :
    coefficients (phase f h) j=
      (phase f h (p n):ℂ)*(coefWeight (s:=s) j:ℂ)*
        ZMod.stdAddChar (oddExp h*vtag f j) := by
  by_cases hj:j=0
  · subst j
    have hrr : phase f h (r (0:ZMod n))= -(phase f h (p n)) := by
      have hclock := (WheelHaar.clock_sq _).mp (odd_char_clock h)
      have hprod : phase f h (r (0:ZMod n))*
          (ZMod.toCircle (oddExp h*((s:ℕ):ZMod (4*s))))^2=phase f h (p n) := by
        rw [← map_nsmul_eq_pow]; unfold phase; rw [← map_add_eq_mul]
        congr 1
        simp [phase,rootTag,p,r,h0,zsmul_eq_mul]
        push_cast
        ring
      rw [hclock,mul_neg_one] at hprod
      exact neg_eq_iff_eq_neg.mp hprod
    have hsc:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
    simp only [coefficients,ite_true,vtag,coefWeight,mul_zero,AddChar.map_zero_eq_one,mul_one,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,hrr,Circle.coe_neg,hs]
    push_cast
    field_simp
    ring
  · simp only [coefficients,ite_eq_right hj,coefWeight,Complex.ofReal_one,mul_one,vtag]
    -- Phase products are additive characters, and the common phase cancels.
    change (ZMod.toCircle (oddExp h*rootTag f s (r j)):ℂ)=
      (ZMod.toCircle (oddExp h*rootTag f s (p n)):ℂ)*ZMod.stdAddChar _
    rw [ZMod.stdAddChar_apply,← Circle.coe_mul,← map_add_eq_mul]
    congr 2
    simp [rootTag,r,p,hj,h0,zsmul_eq_mul]
    push_cast
    ring

private theorem weighted_pair (hs:q n=(s:ℝ)) (f:ZMod n→ZMod (4*s)) (h0:f 0=1)
    (h:ZMod (2*s)) (i j:ZMod n) :
    coefficients (phase f h) i*starRingEnd ℂ (coefficients (phase f h) j)=
      (coefWeight (s:=s) i*coefWeight (s:=s) j:ℝ)*
        ZMod.stdAddChar (oddExp h*(vtag f i-vtag f j)) := by
  rw [relative_coeff hs f h0 h i,relative_coeff hs f h0 h j]
  simp only [map_mul,Complex.conj_ofReal]
  have hchar (x:ZMod (4*s)) : starRingEnd ℂ (ZMod.stdAddChar x)=ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,← AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
  rw [hchar,sub_eq_add_neg,mul_add,mul_neg,map_add_eq_mul,Complex.ofReal_mul]
  have hh : (phase f h (p n):ℂ)*starRingEnd ℂ (phase f h (p n))=1 := by simp [Complex.mul_conj,Circle.normSq_coe]
  calc
    _ = ((phase f h (p n):ℂ)*starRingEnd ℂ (phase f h (p n)))*
        ((coefWeight (s:=s) i:ℂ)*(coefWeight (s:=s) j:ℂ)*
        (ZMod.stdAddChar (oddExp h*vtag f i)*ZMod.stdAddChar (-(oddExp h*vtag f j)))) := by ring
    _ = _ := by rw [hh,one_mul]

/-- Integer-scaled lag after averaging all odd character powers. -/
def lagInt (f:ZMod n→ZMod (4*s)) (d:ZMod n) : ℤ :=
  ∑ j:ZMod n,(if j=0∨j+d=0 then 1 else (s:ℤ))*trace (vtag f (j+d)-vtag f j)

theorem mean_lag (hs:q n=(s:ℝ)) (f:ZMod n→ZMod (4*s)) (h0:f 0=1) (d:ZMod n) (hd:d≠0) :
    ∑ h:ZMod (2*s), (1/(2*(s:ℂ)))*lags (phase f h) ⟨d,hd⟩=(lagInt f d:ℂ)/(s:ℂ) := by
  change (∑ h:ZMod (2*s),(1/(2*(s:ℂ)))*
    ∑ j:ZMod n,coefficients (phase f h) (j+d)*starRingEnd ℂ (coefficients (phase f h) j))=_
  simp_rw [weighted_pair hs f h0,mul_sum,← mul_assoc]
  rw [sum_comm]
  have hsum (j:ZMod n) : (∑ h:ZMod (2*s),1/(2*(s:ℂ))*
      (coefWeight (s:=s) (j+d)*coefWeight (s:=s) j:ℝ)*ZMod.stdAddChar (oddExp h*(vtag f (j+d)-vtag f j)))=
      (coefWeight (s:=s) (j+d)*coefWeight (s:=s) j:ℝ)*
        (trace (vtag f (j+d)-vtag f j):ℂ) := by
    simp_rw [mul_comm (1/(2*(s:ℂ))) _,mul_assoc,← mul_sum]
    rw [mul_sum,odd_grid_mean]
  simp_rw [hsum]
  unfold lagInt
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  have hs0:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  by_cases hj:j=0 <;> by_cases hjd:j+d=0
  · exact False.elim (hd (by simpa [hj] using hjd))
  · simp [coefWeight,hj,hjd,hd,Complex.ofReal_div] <;> ring
  · simp [coefWeight,hj,hjd,hd,Complex.ofReal_div] <;> ring
  · simp [coefWeight,hj,hjd]; field_simp

#print axioms phase_legal
#print axioms relative_coeff
#print axioms mean_lag
end WheelSeedReadout
