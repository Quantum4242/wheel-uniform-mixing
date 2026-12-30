import CyclePilotCoreHasMargin
import CyclePilotDoublePrimePowerPhase
import CyclePilotCoreMarginMoments
import CyclePilotPowerAxis

/-! A uniform negative-margin seed for every odd prime.
The integer distance label may be reduced modulo (p+1)/2 rather than p-1:
distinct reflection pairs still have distinct labels. An independent
uniform pth-root charge cancels the anomalous row and the selected powers. -/
noncomputable section
namespace CyclePilotPrimeSeed
open scoped BigOperators ComplexConjugate
open Finset AddChar CyclePilotReduction CyclePilotPrimePowerPhysical
open CyclePilotPrimePowerCharacterUAM CyclePilotDoublePrimePowerPhase
open CyclePilotCharacterWindow CyclePilotCoreFiniteRetarget CyclePilotCoreMargin
open CyclePilotPhaseCriterion CyclePilotCorrelation CyclePilotOddGapCount CyclePilotAxis

section PrimeLabel
variable {h : ℕ} [NeZero (2*h+1)]
local notation "p" => (2*h+1)
local notation "R" => (h+1)

def label (x : ZMod p) : ZMod R := (oddDistanceLabel 1 h x.val : ℤ)

theorem label_reflect (x : ZMod p) : label (-x) = label x := by
  unfold label
  rw [val_neg_reflect]
  have hx : x.val < 1*p := by simpa only [one_mul] using ZMod.val_lt x
  have he := oddDistanceLabel_reflect 1 h x.val (by decide) hx
  rw [one_mul] at he
  rw [he]

theorem label_rep (x : ZMod p) : label x = -(representative x : ZMod R) := by
  have he : intDistance p x.val = (representative x:ℤ) := by
    unfold intDistance representative
    rw [Nat.cast_min,Nat.cast_sub (ZMod.val_lt x).le]
  unfold label oddDistanceLabel
  rw [one_mul,he]
  norm_num [intDistance]
  push_cast
  have hz : ((R:ℕ):ZMod R)=0 := ZMod.natCast_self R
  push_cast at hz
  linear_combination (2*(representative x:ZMod R))*hz

theorem label_eq_iff (x y : ZMod p) : label x = label y ↔ lam x=lam y := by
  constructor
  · intro he
    rw [label_rep,label_rep] at he
    have he := neg_injective he
    have hx := representative_half (show Odd p from ⟨h,rfl⟩) x
    have hy := representative_half (show Odd p from ⟨h,rfl⟩) y
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he'
    exact (lam_eq_iff _ _).2 (representative_eq_reflect_pair x y he')
  · intro he
    rcases (lam_eq_iff _ _).1 he with h|h
    · rw [h]
    · rw [h,label_reflect]

theorem label_sum : ∑ x : ZMod p,label x=0 := by
  rw [← (finResidue p).sum_comp label]
  have he (x : Fin p) : label ((finResidue p) x) =
      (oddDistanceLabel 1 h x.val : ZMod R) := by
    rw [finResidue_apply,label,ZMod.val_natCast_of_lt x.isLt]
  simp_rw [he,← Int.cast_sum]
  have hh := oddDistanceLabel_fiber_zero 1 h 0 (by decide)
  simp only [zero_add,one_mul] at hh
  rw [hh,Int.cast_zero]

private theorem full_fibre {A : Type*} [AddCommGroup A] (f : ZMod p→A)
    (hp : Nat.Prime p) (hs : ∑ x,f x=0) (q : ℕ) (hq : q.Prime) (hd : q∣p)
    (x : ZMod p) : ∑ i : Fin q,f (x+(i:ℕ) • ((p/q:ℕ):ZMod p))=0 := by
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  let e : Fin p ≃ ZMod p := (finResidue p).trans (Equiv.addLeft x)
  rw [Nat.div_self hp.pos,Nat.cast_one]
  simp_rw [nsmul_eq_mul,mul_one]
  have he (i : Fin p) : x+((i:ℕ):ZMod p)=e i := by simp [e,finResidue_apply]
  simp_rw [he]
  exact (e.sum_comp f).trans hs

end PrimeLabel

variable {N K q : ℕ} [NeZero N] [NeZero K] [NeZero q]
variable (g : ZMod N→ZMod K)

def taggedPhase (a : PhaseIndex K q) (j : ZMod N) : Circle :=
  ZMod.toCircle (g j*a.1.val)*ZMod.toCircle a.2

private theorem tagged_legal (hN : 1<N) (ho : Odd N) (hs : ∀ x,g (-x)=g x)
    (hf : ∀ r : ℕ,r.Prime → r∣N → ∀ x,∑ i : Fin r,g (x+(i:ℕ) • ((N/r:ℕ):ZMod N))=0)
    (hc : ∀ r : ℕ,r.Prime → r∣N → q∣r) (a : PhaseIndex K q) :
    legal (fun j : ZMod N=>lam j) (taggedPhase g a) := by
  have A := tags_legal hN ho (fun j=>g j*a.1.val)
    (fun j=>by rw [hs])
    (fun r hr hd x=>by rw [← sum_mul,hf r hr hd x,zero_mul])
  have B := tags_legal hN ho (fun _ : ZMod N=>a.2) (fun _=>rfl)
    (fun r hr hd x=>by
      have hh : (r:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hc r hr hd)
      simp [nsmul_eq_mul,hh])
  intro w hw
  simp only [taggedPhase,mul_zpow,Finset.prod_mul_distrib,A w hw,B w hw,mul_one]

private theorem diff_phase (a : PhaseIndex K q) (x y : ZMod N) :
    (taggedPhase g a x:ℂ)*conj (taggedPhase g a y:ℂ) =
      ch (scaledCircle a.1.val) (g x-g y) := by
  rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
  change ((ZMod.toCircle (g x*a.1.val)*ZMod.toCircle a.2 *
    (ZMod.toCircle (g y*a.1.val)*ZMod.toCircle a.2)⁻¹ : Circle):ℂ) =
      (ZMod.toCircle ((g x-g y)*a.1.val):ℂ)
  congr 1
  rw [sub_mul,map_sub_eq_div,div_eq_mul_inv]
  group <;> rfl

private theorem sum_phase (a : PhaseIndex K q) (x y : ZMod N) :
    (taggedPhase g a x:ℂ)*(taggedPhase g a y:ℂ) =
      ch (scaledCircle a.1.val) (g x+g y) *
      ch (scaledCircle a.2) (2:ZMod q) := by
  change ((ZMod.toCircle (g x*a.1.val)*ZMod.toCircle a.2 : Circle):ℂ) *
    ((ZMod.toCircle (g y*a.1.val)*ZMod.toCircle a.2 : Circle):ℂ) =
    (ZMod.toCircle ((g x+g y)*a.1.val):ℂ) * (ZMod.toCircle ((2:ZMod q)*a.2):ℂ)
  simp only [add_mul,two_mul,map_add_eq_mul,Circle.coe_mul]
  ring

private theorem diff_mean (hK : 2≤K)
    (hg : ∀ x y : ZMod N,g x=g y ↔ lam x=lam y) (x y : ZMod N) :
    ∑ a : PhaseIndex K q,(phaseWeight K q:ℂ)*
      ((taggedPhase g a x:ℂ)*conj (taggedPhase g a y:ℂ)) =
      if lam x=lam y then 1 else -(1/((K:ℂ)-1)) := by
  classical
  by_cases he : lam x=lam y
  · rw [if_pos he]
    have hl := (hg x y).2 he
    simp_rw [diff_phase g,hl,sub_self]
    change ∑ a : PhaseIndex K q,(phaseWeight K q:ℂ)*
      (scaledCircle a.1.val 0:ℂ)=1
    simp only [AddChar.map_zero_eq_one,Circle.coe_one,mul_one]
    exact_mod_cast (phaseWeight_mass (M:=K) (p:=q) (by omega))
  · rw [if_neg he]
    have hl : g x-g y≠0 := sub_ne_zero.mpr (fun he' => he ((hg x y).1 he'))
    simp_rw [diff_phase g]
    rw [← mul_sum,Fintype.sum_prod_type]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum,nontrivial_ch_sum _ hl]
    have hh' : ((K:ℂ)-1)≠0 := by
      have hh : (1:ℝ)<K := by exact_mod_cast (show 1<K by omega)
      exact_mod_cast (sub_ne_zero.mpr hh.ne' : (K:ℝ)-1≠0)
    have hp' : (q:ℂ)≠0 := by exact_mod_cast (NeZero.ne q)
    simp only [phaseWeight,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_one]
    push_cast
    field_simp [hh',hp']
    <;> ring

private theorem sum_mean (hq : 3≤q) (x y : ZMod N) :
    ∑ a : PhaseIndex K q,(phaseWeight K q:ℂ)*
      ((taggedPhase g a x:ℂ)*(taggedPhase g a y:ℂ))=0 := by
  have h2 : (2:ZMod q)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using he)
    have hh := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  simp_rw [sum_phase g]
  rw [← mul_sum,Fintype.sum_prod_type]
  simp_rw [← mul_sum,full_ch_sum,if_neg h2,mul_zero,sum_const,smul_zero,mul_zero]

private theorem pow_mean (k : ℤ) (hk : ¬(q:ℤ)∣k) (x : ZMod N) :
    ∑ a : PhaseIndex K q,(phaseWeight K q:ℂ)*
      ((taggedPhase g a x)^k:Circle)=0 := by
  simp only [taggedPhase,mul_zpow,Circle.coe_mul]
  rw [← mul_sum,Fintype.sum_prod_type]
  simp_rw [←mul_sum,root_power_sum k hk,mul_zero,sum_const,smul_zero,mul_zero]

theorem tagged_hasMargin (hm : 1<N) (ho : Odd N) (hq : 3≤q) (hK : 2≤K)
    (hg : ∀ x y : ZMod N,g x=g y ↔ lam x=lam y)
    (hf : ∀ r : ℕ,r.Prime → r∣N → ∀ x,∑ i : Fin r,g (x+(i:ℕ) • ((N/r:ℕ):ZMod N))=0)
    (hc : ∀ r : ℕ,r.Prime → r∣N → q∣r) (δ : ℝ)
    (hδ : (N:ℝ)-1=(δ+1)*((K:ℝ)-1))
    (P : Finset ℤ) (hP : ∀ k∈P,¬(q:ℤ)∣k) :
    HasMargin N δ P := by
  have hs (x : ZMod N) : g (-x)=g x := (hg _ _).2 (lam_neg x)
  apply HasMargin.ofLaw (I:=PhaseIndex K q)
  refine ⟨fun _=>phaseWeight K q,taggedPhase g,fun a=>by
    unfold phaseWeight; have hR : (1:ℝ)<K := by exact_mod_cast (show 1<K by omega)
    positivity,phaseWeight_mass hK,tagged_legal g hm ho hs hf hc,
    fun a i=>by rw [taggedPhase,taggedPhase,hs],?_,?_,?_⟩
  · intro d hd
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [diff_mean g hK hg]
    obtain ⟨j,he,huniq⟩ := unique_equal_gap ho d hd
    rw [← sum_erase_add _ _ (mem_univ j)]
    have he' : ∑ i ∈ (univ : Finset (ZMod N)).erase j,
        (if lam (i+d)=lam i then (1:ℂ) else -(1/((K:ℂ)-1))) =
          ((N-1:ℕ):ℂ)*(-(1/((K:ℂ)-1))) := by
      have H (i : ZMod N) (hi : i∈(univ : Finset (ZMod N)).erase j) :
          lam (i+d)≠lam i := fun e=>(mem_erase.mp hi).1 (huniq i e)
      calc
        _ = ∑ i ∈ (univ : Finset (ZMod N)).erase j, -(1/((K:ℂ)-1)) :=
          sum_congr rfl (fun i hi=>if_neg (H i hi))
        _ = _ := by simp [card_erase_of_mem (mem_univ j),ZMod.card,nsmul_eq_mul]
    rw [he',if_pos he,Nat.cast_sub (by omega : 1≤N)]
    push_cast
    have hKR : (1:ℝ)<K := by exact_mod_cast (show 1<K by omega)
    have hKC : (K:ℂ)-1≠0 := by exact_mod_cast (sub_ne_zero.mpr hKR.ne' : (K:ℝ)-1≠0)
    have hδC : (N:ℂ)-1=((δ:ℂ)+1)*((K:ℂ)-1) := by exact_mod_cast hδ
    rw [hδC]
    field_simp [hKC]
    <;> ring
  · intro d
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [sum_mean g hq,sum_const,smul_zero]
  · intro k hk
    exact pow_mean g k (hP k hk) _

theorem prime_hasMargin {n : ℕ} [NeZero n] (hp : n.Prime) (ho : Odd n)
    (P : Finset ℤ) (hP : ∀ k∈P, ¬(n:ℤ)∣k) : HasMargin n 1 P := by
  obtain ⟨h,rfl⟩ := ho
  have h1 : 0<h := by have := hp.two_le; omega
  exact tagged_hasMargin (q:=2*h+1) label hp.one_lt ⟨h,rfl⟩ (by omega) (by omega)
    label_eq_iff (full_fibre _ hp label_sum)
    (fun r hr hd=>by obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd; exact dvd_refl _)
    1 (by push_cast; ring) P hP


private def tag9 (x : ZMod 9) : ZMod 7 :=
  ![5,0,3,1,4,4,1,3,0] ⟨x.val,x.val_lt⟩

private def tag25 (x : ZMod 25) : ZMod 19 :=
  ![4,3,5,13,11,10,9,2,6,14,7,1,12,12,1,7,14,6,2,9,10,11,13,5,3] ⟨x.val,x.val_lt⟩

theorem margin9 (P : Finset ℤ) (hP : ∀ k∈P,¬(3:ℤ)∣k) :
    HasMargin 9 (1/3) P := by
  have hprime (p : ℕ) (hp : Nat.Prime p) (hd : p∣9) : p=3 :=
    (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 (hp.dvd_of_dvd_pow (by simpa using hd : p∣3^2))
  apply tagged_hasMargin (q:=3) tag9 (by decide) (by decide) (by decide) (by decide) _ _ _
    (1/3) (by norm_num) P hP
  · intro x y
    rw [lam_eq_iff]
    exact (by decide : ∀ x y : ZMod 9,tag9 x=tag9 y ↔ x=y ∨ x= -y) x y
  · intro r hr hd x
    have he := hprime r hr hd
    subst r
    exact (by decide : ∀ x : ZMod 9, ∑ i : Fin 3,tag9 (x+(i:ℕ) • (3:ZMod 9))=0) x
  · intro r hr hd
    rw [hprime r hr hd]

theorem margin25 (P : Finset ℤ) (hP : ∀ k∈P,¬(5:ℤ)∣k) :
    HasMargin 25 (1/3) P := by
  have hprime (p : ℕ) (hp : Nat.Prime p) (hd : p∣25) : p=5 :=
    (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 (hp.dvd_of_dvd_pow (by simpa using hd : p∣5^2))
  apply tagged_hasMargin (q:=5) tag25 (by decide) (by decide) (by decide) (by decide) _ _ _
    (1/3) (by norm_num) P hP
  · intro x y
    rw [lam_eq_iff]
    exact (by decide : ∀ x y : ZMod 25,tag25 x=tag25 y ↔ x=y ∨ x= -y) x y
  · intro r hr hd x
    have he := hprime r hr hd
    subst r
    exact (by decide : ∀ x : ZMod 25, ∑ i : Fin 5,tag25 (x+(i:ℕ) • (5:ZMod 25))=0) x
  · intro r hr hd
    rw [hprime r hr hd]

#print axioms margin9
#print axioms margin25
#print axioms tagged_hasMargin
#print axioms prime_hasMargin
end CyclePilotPrimeSeed

