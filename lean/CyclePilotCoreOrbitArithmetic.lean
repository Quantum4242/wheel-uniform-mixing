import CyclePilotSixthFastSquared

namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
variable {N : ℕ} [NeZero N]

def kernelRow {A : Type*} (K : A→A→ℤ) (t : ZMod N→A) (h : ZMod N) : ℤ :=
  ∑ x,K (t (x+h)) (t x)

theorem kernelRow_unit {A : Type*} (K : A→A→ℤ) (t : ZMod N→A)
    (u : UnitIndex N) (h : ZMod N) :
    kernelRow K (fun x=>t ((u:ZMod N)*x)) h=kernelRow K t ((u:ZMod N)*h) := by
  unfold kernelRow
  apply Fintype.sum_equiv u.mulLeft
  intro x
  change K (t ((u:ZMod N)*(x+h))) (t ((u:ZMod N)*x)) =
    K (t ((u:ZMod N)*x+(u:ZMod N)*h)) (t ((u:ZMod N)*x))
  rw [mul_add]

def aggregate (v : ℕ) (F : ZMod N→ℤ) : ℤ :=
  ∑ h,if v∣h.val.gcd N then F h else 0

theorem aggregate_sub (v : ℕ) (F G : ZMod N→ℤ) :
    aggregate v (fun h=>F h-G h)=aggregate v F-aggregate v G := by
  unfold aggregate
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro h hh
  split_ifs <;> simp_all

theorem aggregate_mul (v : ℕ) (D : ℤ) (F : ZMod N→ℤ) :
    aggregate v (fun h=>D*F h)=D*aggregate v F := by
  unfold aggregate
  rw [mul_sum]
  apply sum_congr rfl
  intro h hh
  split_ifs <;> simp_all

/-- Equal divisor aggregates certify the exact orbit-sum target when
the target is unit invariant. No orbit multiplicity enumeration. -/
theorem orbit_target (F G : ZMod N→ℤ)
    (hG : ∀ u : UnitIndex N, ∀ h,G ((u:ZMod N)*h)=G h)
    (hagg : ∀ v∈N.divisors,aggregate v F=aggregate v G) (h : ZMod N) :
    orbitSum F h=(Fintype.card (UnitIndex N):ℤ)*G h := by
  let R : ZMod N→ℤ := fun h=>F h-G h
  have hR (v : ℕ) (hv : v∈N.divisors) : aggregate v R=0 := by
    rw [show aggregate v R=aggregate v F-aggregate v G from aggregate_sub v F G,hagg v hv,sub_self]
  have hg : h.val.gcd N∈N.divisors := Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right _ _,NeZero.ne N⟩
  have hc : classSum R (h.val.gcd N)=0 := by
    rw [class_sums_of_constant_aggregates R 0 hR _ hg]
    split_ifs <;> rfl
  have hh := orbitSum_zero_of_classSum_zero R h hc
  unfold orbitSum R at hh
  simp only [sum_sub_distrib,hG,sum_const,card_univ,nsmul_eq_mul] at hh
  exact sub_eq_zero.mp hh

variable {A J : Type*} [Fintype J]

def weightedRow (K : A→A→ℤ) (t : J→ZMod N→A) (W : J→ℤ) (h : ZMod N) : ℤ :=
  ∑ a,W a*kernelRow K (t a) h

theorem aggregate_weighted (K : A→A→ℤ) (t : J→ZMod N→A) (W : J→ℤ) (v : ℕ) :
    aggregate v (weightedRow K t W) = ∑ a,W a*aggregate v (kernelRow K (t a)) := by
  unfold aggregate weightedRow
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  by_cases hd : v∣h.val.gcd N <;> simp [hd]

theorem orbitSum_weighted (K : A→A→ℤ) (t : J→ZMod N→A) (W : J→ℤ) (h : ZMod N) :
    orbitSum (weightedRow K t W) h =
      ∑ a: J, ∑ u:UnitIndex N,W a*kernelRow K (fun x=>t a ((u:ZMod N)*x)) h := by
  unfold orbitSum weightedRow
  rw [sum_comm]
  simp_rw [kernelRow_unit]

def scaledTarget (num den L c : ℤ) (h : ZMod N) : ℤ :=
  if h=0 then c*den*(N:ℤ)*L else -(c*num*L)

theorem scaledTarget_unit (num den L c : ℤ) (u : UnitIndex N) (h : ZMod N) :
    scaledTarget num den L c ((u:ZMod N)*h)=scaledTarget num den L c h := by
  unfold scaledTarget
  have hu : (u:ZMod N)*h=0 ↔ h=0 := by
    constructor
    · intro hh
      exact u.isUnit.mul_left_cancel (by simpa using hh)
    · rintro rfl
      simp
  simp only [hu]

#print axioms kernelRow_unit
#print axioms orbit_target
#print axioms aggregate_weighted
#print axioms orbitSum_weighted
#print axioms scaledTarget_unit
end CyclePilotCoreMargin
