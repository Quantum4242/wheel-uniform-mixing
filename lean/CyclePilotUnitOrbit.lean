import CyclePilotCanonicalRadicalLift
import Mathlib.Data.ZMod.Units

/-! Unit-multiplication orbits in ZMod N are exactly GCD classes.
The principal unit-times-divisor theorem is supplied by Mathlib. -/
namespace CyclePilotOrbit
variable {N : ℕ} [NeZero N]

theorem unit_mul_addOrder (u : (ZMod N)ˣ) (x : ZMod N) :
    addOrderOf ((u:ZMod N)*x)=addOrderOf x := by
  apply addOrderOf_eq_addOrderOf_iff.mpr
  intro k
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_left_comm]
  constructor
  · intro h
    exact u.isUnit.mul_left_cancel (by simpa using h)
  · intro h
    rw [h,mul_zero]

theorem actual_addOrder (x : ZMod N) :
    addOrderOf x=N/(x.val.gcd N) := by
  rw [← ZMod.natCast_zmod_val x,ZMod.addOrderOf_coe _ (NeZero.ne N)]
  simp [Nat.gcd_comm,ZMod.natCast_zmod_val]

theorem quotient_divisor_injective {a b : ℕ} (ha : a∣N) (hb : b∣N)
    (h : N/a=N/b) : a=b := by
  have hq : 0<N/a := by
    have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
    have ha0 : 0<a := Nat.pos_of_ne_zero (fun he => by subst a; simp_all)
    exact Nat.div_pos (Nat.le_of_dvd hN ha) ha0
  apply Nat.eq_of_mul_eq_mul_left hq
  calc
    (N/a)*a=N := Nat.div_mul_cancel ha
    _=(N/b)*b := (Nat.div_mul_cancel hb).symm
    _=(N/a)*b := by rw [h]

theorem gcd_eq_of_unit_mul (u : (ZMod N)ˣ) (x : ZMod N) :
    ((u:ZMod N)*x).val.gcd N = x.val.gcd N := by
  have h := unit_mul_addOrder u x
  rw [actual_addOrder,actual_addOrder] at h
  exact quotient_divisor_injective (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) h

theorem gcd_eq_iff_unit_mul (x y : ZMod N) :
    x.val.gcd N=y.val.gcd N ↔ ∃ u : (ZMod N)ˣ, (u:ZMod N)*x=y := by
  constructor
  · intro h
    obtain ⟨a,ha,u,hu,hx⟩ := ZMod.eq_unit_mul_divisor x
    obtain ⟨b,hb,v,hv,hy⟩ := ZMod.eq_unit_mul_divisor y
    obtain ⟨U,rfl⟩ := hu
    obtain ⟨V,rfl⟩ := hv
    have horder : addOrderOf x=addOrderOf y := by rw [actual_addOrder,actual_addOrder,h]
    rw [hx,hy,unit_mul_addOrder,unit_mul_addOrder,
      ZMod.addOrderOf_coe _ (NeZero.ne N),ZMod.addOrderOf_coe _ (NeZero.ne N),
      Nat.gcd_eq_right ha,Nat.gcd_eq_right hb] at horder
    have hab := quotient_divisor_injective ha hb horder
    subst b
    refine ⟨V*U⁻¹,?_⟩
    rw [hx,hy]
    simp [mul_assoc]
  · rintro ⟨u,rfl⟩
    exact (gcd_eq_of_unit_mul u x).symm

#print axioms unit_mul_addOrder
#print axioms actual_addOrder
#print axioms quotient_divisor_injective
#print axioms gcd_eq_of_unit_mul
#print axioms gcd_eq_iff_unit_mul
end CyclePilotOrbit

