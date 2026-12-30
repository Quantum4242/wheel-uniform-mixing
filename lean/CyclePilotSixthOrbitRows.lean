import CyclePilotSixthClassAggregate
import CyclePilotUnitOrbit

/-! Integer unit-orbit averaging, without a stabilizer cardinal
calculation: a unit average is constant on each gcd class and its
class sum is the original class sum times the number of units. -/
namespace CyclePilotSixthCertificate
open Finset CyclePilotOrbit
variable {N : ℕ} [NeZero N]
abbrev UnitIndex (N : ℕ) := (ZMod N)ˣ

def orbitSum (F : ZMod N → ℤ) (h : ZMod N) : ℤ :=
  ∑ u : UnitIndex N, F ((u : ZMod N)*h)

theorem orbitSum_mul (F : ZMod N → ℤ) (u : UnitIndex N) (h : ZMod N) :
    orbitSum F ((u : ZMod N)*h) = orbitSum F h := by
  unfold orbitSum
  calc
    _ = ∑ v : UnitIndex N, F ((((v*u) : UnitIndex N):ZMod N)*h) := by
      apply sum_congr rfl
      intro v hv
      simp [mul_assoc]
    _ = _ := Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun _ => rfl)

theorem orbitSum_class (F : ZMod N → ℤ) (x y : ZMod N)
    (h : x.val.gcd N=y.val.gcd N) : orbitSum F x=orbitSum F y := by
  obtain ⟨u,rfl⟩ := (gcd_eq_iff_unit_mul x y).mp h
  exact (orbitSum_mul F u x).symm

theorem classSum_unit (F : ZMod N → ℤ) (g : ℕ) (u : UnitIndex N) :
    classSum (fun x => F ((u:ZMod N)*x)) g = classSum F g := by
  unfold classSum
  apply Fintype.sum_equiv u.mulLeft
  intro x
  change (if x.val.gcd N=g then F ((u:ZMod N)*x) else 0) =
    (if (((u:ZMod N)*x).val.gcd N)=g then F ((u:ZMod N)*x) else 0)
  simp only [gcd_eq_of_unit_mul]

theorem classSum_orbitSum (F : ZMod N → ℤ) (g : ℕ) :
    classSum (orbitSum F) g = (Fintype.card (UnitIndex N):ℤ) * classSum F g := by
  classical
  calc
    _ = ∑ x : ZMod N, ∑ u : UnitIndex N,
        if x.val.gcd N=g then F ((u:ZMod N)*x) else 0 := by
      unfold classSum orbitSum
      apply sum_congr rfl
      intro x hx
      by_cases he : x.val.gcd N=g <;> simp [he]
    _ = ∑ u : UnitIndex N, classSum (fun x => F ((u:ZMod N)*x)) g := sum_comm
    _ = _ := by simp_rw [classSum_unit]; simp

/-- Zero original class sum implies that the uniform unit average
vanishes at every point in that class. -/
theorem orbitSum_zero_of_classSum_zero (F : ZMod N → ℤ) (h : ZMod N)
    (hz : classSum F (h.val.gcd N)=0) : orbitSum F h=0 := by
  classical
  let S : Finset (ZMod N) := univ.filter (fun x => x.val.gcd N=h.val.gcd N)
  have hh : h∈S := by simp [S]
  have hcard : (0:ℤ) < S.card := by exact_mod_cast card_pos.mpr ⟨h,hh⟩
  have hsum : classSum (orbitSum F) (h.val.gcd N) = (S.card:ℤ)*orbitSum F h := by
    unfold classSum
    rw [← sum_filter]
    change ∑ x ∈ S, orbitSum F x = _
    calc
      _ = ∑ x ∈ S, orbitSum F h := by
        apply sum_congr rfl
        intro x hx
        exact orbitSum_class F x h (mem_filter.mp hx).2
      _ = _ := by simp
  rw [classSum_orbitSum, hz, mul_zero] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left hcard.ne'

theorem atomRow_unit (A : ZMod N → ZMod 6) (u : UnitIndex N) (h : ZMod N) :
    atomRow (fun x => A ((u:ZMod N)*x)) h = atomRow A ((u:ZMod N)*h) := by
  unfold atomRow
  apply Fintype.sum_equiv u.mulLeft
  intro x
  change cos2 (A ((u:ZMod N)*(x+h))-A ((u:ZMod N)*x)) =
    cos2 (A ((u:ZMod N)*x+(u:ZMod N)*h)-A ((u:ZMod N)*x))
  rw [mul_add]

theorem zeroCount_unit (u : UnitIndex N) (h : ZMod N) :
    zeroCount ((u:ZMod N)*h) = zeroCount h := by
  symm
  unfold zeroCount
  apply Fintype.sum_equiv u.mulLeft
  intro x
  change (if x+h=x ∨ x+h= -x then (2:ℤ) else 0) =
    (if (u:ZMod N)*x+(u:ZMod N)*h=(u:ZMod N)*x ∨
      (u:ZMod N)*x+(u:ZMod N)*h= -((u:ZMod N)*x) then 2 else 0)
  have h₁ : (u:ZMod N)*x+(u:ZMod N)*h=(u:ZMod N)*x ↔ x+h=x := by
    rw [← mul_add]
    exact ⟨u.isUnit.mul_left_cancel, fun e => by rw [e]⟩
  have h₂ : (u:ZMod N)*x+(u:ZMod N)*h= -((u:ZMod N)*x) ↔ x+h= -x := by
    rw [← mul_add, ← mul_neg]
    exact ⟨u.isUnit.mul_left_cancel, fun e => by rw [e]⟩
  simp only [h₁,h₂]

#print axioms orbitSum_class
#print axioms classSum_orbitSum
#print axioms orbitSum_zero_of_classSum_zero
#print axioms atomRow_unit
#print axioms zeroCount_unit
end CyclePilotSixthCertificate
