import CyclePilotRootIntegerMask

/-! Harmonic full-root labels on squarefree odd prime coordinates.
Lower-axis scales encode only zero flags, upper-axis scales use the
verified integer harmonic unit mask. -/
open scoped BigOperators
namespace CyclePilotFullRootLabel
open Finset CyclePilotAxis CyclePilotResidueBlock
variable {N : ℕ} [NeZero N]

abbrev Coordinates (N : ℕ) := ∀ i : PrimeAxis N, ZMod i.val

theorem primeAxis_odd (ho : Odd N) (i : PrimeAxis N) : Odd i.val := by
  apply (primeAxis_prime i).odd_of_ne_two
  intro h
  have hd := primeAxis_dvd i
  rw [h] at hd
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)

def lowerScale (i j : PrimeAxis N) (a : ZMod j.val) : ZMod i.val :=
  if a=0 then 1-(j.val:ZMod i.val) else 1

theorem lowerScale_sum (i j : PrimeAxis N) :
    ∑ a : ZMod j.val, lowerScale i j a=0 := by
  classical
  have he (a : ZMod j.val) : lowerScale i j a=1-(if a=0 then (j.val:ZMod i.val) else 0) := by
    unfold lowerScale
    split_ifs <;> simp
  simp_rw [he]
  simp [sum_sub_distrib,ZMod.card,nsmul_eq_mul]

theorem lowerScale_ne_zero (i j : PrimeAxis N) (h : j.val < i.val) (a : ZMod j.val) :
    lowerScale i j a≠0 := by
  letI : Fact (Nat.Prime i.val) := ⟨primeAxis_prime i⟩
  by_cases ha : a=0
  · intro hz
    have hh : ((j.val-1:ℕ):ZMod i.val)=0 := by
      rw [Nat.cast_sub (by have := (primeAxis_prime j).two_le; omega)]
      simp only [lowerScale,ite_eq_left ha] at hz
      linear_combination -hz
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega : j.val-1 < i.val),ZMod.val_zero] at hv
    have := (primeAxis_prime j).two_le
    omega
  · simp [lowerScale,ha,one_ne_zero]

def crossScale (i j : PrimeAxis N) (a : ZMod j.val) : ZMod i.val :=
  if j.val < i.val then lowerScale i j a else (primeIntegerMask a:ZMod i.val)

theorem crossScale_sum (i j : PrimeAxis N) :
    ∑ a : ZMod j.val, crossScale i j a=0 := by
  by_cases h : j.val < i.val
  · simpa only [crossScale,ite_eq_left h] using lowerScale_sum i j
  · have hh := congrArg (fun x : ℤ => (x:ZMod i.val)) (primeIntegerMask_sum (p:=j.val))
    simpa only [crossScale,ite_eq_right h,Int.cast_sum,Int.cast_zero] using hh

theorem crossScale_ne_zero (ho : Odd N) (i j : PrimeAxis N) (a : ZMod j.val) :
    crossScale i j a≠0 := by
  letI : Fact (Nat.Prime i.val) := ⟨primeAxis_prime i⟩
  by_cases h : j.val < i.val
  · simpa only [crossScale,ite_eq_left h] using lowerScale_ne_zero i j h a
  · have hh := signed_power_two_unit (L:=i.val) (primeAxis_odd ho i) _
      (primeIntegerMask_signed (primeAxis_prime j) (primeAxis_odd ho j) a)
    simpa only [crossScale,ite_eq_right h] using hh.ne_zero

theorem prime_field_sum (ho : Odd N) (i : PrimeAxis N) :
    ∑ a : ZMod i.val, a=0 := by
  let e : ZMod i.val ≃ ZMod i.val := Equiv.neg _
  have hh : (∑ a : ZMod i.val, -a)=∑ a : ZMod i.val, a := e.sum_comp (fun a : ZMod i.val => a)
  rw [sum_neg_distrib] at hh
  have h₂ : (2:ZMod i.val)*(∑a : ZMod i.val,a)=2*0 := by linear_combination -hh
  have hu : IsUnit (2:ZMod i.val) :=
    (ZMod.isUnit_iff_coprime 2 i.val).mpr (primeAxis_odd ho i).coprime_two_left
  exact hu.mul_left_cancel h₂

def scale (x : Coordinates N) (i : PrimeAxis N) : ZMod i.val :=
  ∏ j∈(Finset.univ : Finset (PrimeAxis N)).erase i, crossScale i j (x j)

def H (x : Coordinates N) : Coordinates N :=
  fun i => x i * scale x i

theorem scale_ne_zero (ho : Odd N) (x : Coordinates N) (i : PrimeAxis N) :
    scale x i≠0 := by
  letI : Fact (Nat.Prime i.val) := ⟨primeAxis_prime i⟩
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => crossScale_ne_zero ho i j (x j))

theorem H_zero_iff (ho : Odd N) (x : Coordinates N) (i : PrimeAxis N) :
    H x i=0 ↔ x i=0 := by
  letI : Fact (Nat.Prime i.val) := ⟨primeAxis_prime i⟩
  simp [H,mul_eq_zero,scale_ne_zero ho x i]

/-- Every actual coordinate fibre of the full-root label vanishes. -/
theorem H_fibre_zero (ho : Odd N) (x : Coordinates N) (k : PrimeAxis N) :
    ∑ y : ZMod k.val, H (Function.update x k y)=0 := by
  funext i
  rw [Finset.sum_apply]
  by_cases hk : k=i
  · subst k
    have he (y : ZMod i.val) : H (Function.update x i y) i=y*scale x i := by
      unfold H scale
      rw [Function.update_self]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [he]
    rw [← sum_mul,prime_field_sum ho i,zero_mul]
    rfl
  · have hm : k∈(Finset.univ : Finset (PrimeAxis N)).erase i := by simp [hk]
    have he (y : ZMod k.val) :
        H (Function.update x k y) i =
          x i * (crossScale i k y *
            ∏ j∈((Finset.univ : Finset (PrimeAxis N)).erase i).erase k, crossScale i j (x j)) := by
      unfold H scale
      rw [Function.update_of_ne (Ne.symm hk),← Finset.mul_prod_erase _ _ hm,Function.update_self]
      congr 2
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [he,← mul_assoc]
    rw [← sum_mul,← mul_sum,crossScale_sum,mul_zero,zero_mul]
    rfl

#print axioms primeAxis_odd
#print axioms lowerScale_sum
#print axioms lowerScale_ne_zero
#print axioms crossScale_sum
#print axioms crossScale_ne_zero
#print axioms prime_field_sum
#print axioms scale_ne_zero
#print axioms H_zero_iff
#print axioms H_fibre_zero
end CyclePilotFullRootLabel

