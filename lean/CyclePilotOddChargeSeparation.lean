import CyclePilotRootAuxiliaryHaar
import CyclePilotOddGapCount
import CyclePilotTwiceOddHaar

/-! Exact full-root versus real-root-sum charge separation in odd order.
The single exceptional equality is the eigenvalue -1 (third root orbit). -/
noncomputable section
namespace CyclePilotOddChargeSeparation
open scoped BigOperators ComplexConjugate
open CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount AddChar
variable {m : ℕ} [NeZero m]

theorem root_mul_neg (i : ZMod m) : χ i*χ (-i)=1 := by
  rw [← map_add_eq_mul,add_neg_cancel,map_zero_eq_one]

theorem root_ne_zero (i : ZMod m) : χ i≠0 := by
  intro h
  have he := root_mul_neg i
  rw [h,zero_mul] at he
  norm_num at he

theorem root_conj (i : ZMod m) : conj (χ i)=χ (-i) := by
  change starRingEnd ℂ (ZMod.stdAddChar i)=ZMod.stdAddChar (-i)
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,← Circle.coe_inv,Circle.coe_inv_eq_conj]

private theorem two_inj (hm : Odd m) : Function.Injective (fun i : ZMod m=>2*i) := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 2 m).2 hm.coprime_two_left
  have hu' : (u:ZMod m)=2 := by exact_mod_cast hu
  intro i j h
  change (2:ZMod m)*i=2*j at h
  rw [← hu'] at h
  have h' := congrArg (fun a : ZMod m=>(↑u⁻¹ : ZMod m)*a) h
  simpa [← mul_assoc] using h'

theorem root_add_ne_zero (hm : Odd m) (i j : ZMod m) : χ i+χ j≠0 := by
  intro h
  have he : χ i = -χ j := eq_neg_of_add_eq_zero_left h
  have hs : χ (i+i)=χ (j+j) := by
    change ZMod.stdAddChar (i+i)=ZMod.stdAddChar (j+j)
    rw [map_add_eq_mul,map_add_eq_mul]
    change χ i*χ i=χ j*χ j
    rw [he]; ring
  have hh := ZMod.injective_stdAddChar hs
  have h2 : (2:ZMod m)*i=2*j := by linear_combination hh
  have hij := two_inj hm h2
  subst j
  exact root_ne_zero i (by linear_combination h/2)

theorem root_real_eq_one (hm : Odd m) (i : ZMod m) (r : ℝ) (h : χ i=(r:ℂ)) : i=0 := by
  have hc := congrArg (starRingEnd ℂ) h
  rw [root_conj,Complex.conj_ofReal,← h] at hc
  have hi := ZMod.injective_stdAddChar hc
  apply two_inj hm
  change (2:ZMod m)*i=2*0
  linear_combination -hi

theorem root_sum_eq_one_impossible (hm : Odd m) (i : ZMod m) : lam i≠1 := by
  intro h
  have he : χ i+χ (-i)=1 := by
    change eigenvalue i=1
    rw [eigenvalue_real,h,Complex.ofReal_one]
  have hz := root_mul_neg i
  have hpoly : (χ i)^2-χ i+1=0 := by linear_combination χ i*he-hz
  have hc : (χ i)^3+1=0 := by linear_combination (χ i+1)*hpoly
  have he3 : χ (i+i+i) + χ (0:ZMod m)=0 := by
    change ZMod.stdAddChar (i+i+i)+ZMod.stdAddChar (0:ZMod m)=0
    rw [map_add_eq_mul,map_add_eq_mul,map_zero_eq_one]
    linear_combination hc
  exact root_add_ne_zero hm _ _ he3

theorem third_eigenvalue (hd : 3∣m) : lam ((m/3:ℕ):ZMod m) = -1 := by
  have hm : 0<m := NeZero.pos m
  have hl : m/3<m := Nat.div_lt_self hm (by decide)
  rw [lam_cos,ZMod.val_natCast_of_lt hl]
  have hprod : (3:ℝ)*(m/3:ℕ)=m := by exact_mod_cast Nat.mul_div_cancel' hd
  have hmR : (m:ℝ)≠0 := by exact_mod_cast NeZero.ne m
  have harg : 2*Real.pi*(m/3:ℕ)/(m:ℝ)=Real.pi-Real.pi/3 := by field_simp; nlinarith [Real.pi_pos]
  rw [harg,Real.cos_pi_sub,Real.cos_pi_div_three]
  norm_num

theorem minus_one_forces_three (i : ZMod m) (h : lam i = -1) : 3∣m := by
  have he : χ i+χ (-i)= -1 := by
    change eigenvalue i= -1
    rw [eigenvalue_real,h]
    norm_num
  have hz := root_mul_neg i
  have hpoly : (χ i)^2+χ i+1=0 := by linear_combination χ i*he-hz
  have hc : (χ i)^3=1 := by linear_combination (χ i-1)*hpoly
  have he3 : χ (i+i+i)=χ (0:ZMod m) := by
    change ZMod.stdAddChar (i+i+i)=ZMod.stdAddChar (0:ZMod m)
    rw [map_add_eq_mul,map_add_eq_mul,map_zero_eq_one]
    linear_combination hc
  have h3 := ZMod.injective_stdAddChar he3
  by_contra hd
  have hu : IsUnit (3:ZMod m) :=
    (ZMod.isUnit_iff_coprime 3 m).2 (Nat.prime_three.coprime_iff_not_dvd.mpr hd)
  obtain ⟨u,hu⟩ := hu
  have hu' : (u:ZMod m)=3 := by exact_mod_cast hu
  have hi : (3:ZMod m)*i=0 := by linear_combination h3
  rw [← hu'] at hi
  have hn := congrArg (fun a : ZMod m=>(↑u⁻¹:ZMod m)*a) hi
  have hz0 : i=0 := by simpa [← mul_assoc] using hn
  rw [hz0] at h
  norm_num [lam,eigenvalue] at h

theorem exceptional_charge (hm : Odd m) (i j : ZMod m)
    (h : χ i= -(lam j:ℂ)) :
    i=0 ∧ 3∣m ∧ (j=((m/3:ℕ):ZMod m) ∨ j= -((m/3:ℕ):ZMod m)) := by
  have hi := root_real_eq_one hm i (-(lam j)) (by simpa using h)
  have hj : lam j= -1 := by
    rw [hi] at h
    change ZMod.stdAddChar (0:ZMod m)= -(lam j:ℂ) at h
    rw [map_zero_eq_one] at h
    exact_mod_cast (show (lam j:ℂ) = -1 by linear_combination h)
  have hd := minus_one_forces_three j hj
  have hq := third_eigenvalue hd
  exact ⟨hi,hd,(lam_eq_iff _ _).mp (hj.trans hq.symm)⟩

theorem opposite_charge_impossible (hm : Odd m) (i j : ZMod m) :
    χ i≠(lam j:ℂ) := by
  intro h
  have hi := root_real_eq_one hm i (lam j) h
  rw [hi] at h
  change ZMod.stdAddChar (0:ZMod m)= (lam j:ℂ) at h
  rw [map_zero_eq_one] at h
  exact root_sum_eq_one_impossible hm j (by exact_mod_cast h.symm)

#print axioms root_add_ne_zero
#print axioms root_real_eq_one
#print axioms root_sum_eq_one_impossible
#print axioms third_eigenvalue
#print axioms minus_one_forces_three
#print axioms exceptional_charge
#print axioms opposite_charge_impossible
end CyclePilotOddChargeSeparation
