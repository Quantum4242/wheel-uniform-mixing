import CyclePilotEvenPrimeMask
import CyclePilotCanonicalRadicalLift

/-! Canonical reflection-even modular unit mask on any squarefree odd root. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotEvenRoot
open Finset CyclePilotAxis CyclePilotFullRootLabel CyclePilotResidueBlock
variable {N : ℕ} [NeZero N]

def evenTensor (x : Coordinates N) : ℤ := ∏ i,evenPrimeMask (x i)

theorem evenTensor_reflect (x : Coordinates N) : evenTensor (fun i=> -x i)=evenTensor x := by
  unfold evenTensor
  apply prod_congr rfl
  intro i _
  exact evenPrimeMask_reflect _

theorem evenTensor_fibre (ho : Odd N) (x : Coordinates N) (i : PrimeAxis N) :
    ∑ a : ZMod i.val,evenTensor (Function.update x i a)=0 := by
  classical
  have h (y : ZMod i.val) : evenTensor (Function.update x i y)=
      evenPrimeMask y * ∏ j∈(Finset.univ : Finset (PrimeAxis N)).erase i,evenPrimeMask (x j) := by
    unfold evenTensor
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h3 : 3 ≤ i.val := by
    have hh := (primeAxis_prime i).two_le
    obtain ⟨k,hk⟩ := primeAxis_odd ho i
    omega
  simp_rw [h]
  rw [← sum_mul,evenPrimeMask_sum h3 (primeAxis_odd ho i),zero_mul]

def evenRootMask (a : ZMod N) : ℤ := evenTensor (primeCoordinates a)

theorem evenRootMask_reflect (a : ZMod N) : evenRootMask (-a)=evenRootMask a := by
  change evenTensor (axisPoint primeAxis_dvd (-a))=evenTensor (axisPoint primeAxis_dvd a)
  rw [axisPoint_neg,evenTensor_reflect]

theorem evenRootMask_signed (a : ZMod N) : SignedPowerTwo (evenRootMask a) := by
  unfold evenRootMask evenTensor
  exact signedPowerTwo_prod _ _ (fun _ _=>evenPrimeMask_signed _)

theorem evenRootMask_fibre (ho : Odd N) (hsq : Squarefree N) (p : ℕ)
    (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
    ∑ l : Fin p, evenRootMask (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
  subst p
  exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
    (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i))
    evenTensor (evenTensor_fibre ho) i a

def rootModMask (M : ℕ) (a : ZMod N) : ZMod M := (evenRootMask a:ℤ)

theorem rootModMask_reflect (M : ℕ) (a : ZMod N) : rootModMask M (-a)=rootModMask M a := by
  simp [rootModMask,evenRootMask_reflect]

theorem rootModMask_unit (M : ℕ) [NeZero M] (hoM : Odd M) (a : ZMod N) :
    IsUnit (rootModMask M a) := signed_power_two_unit hoM _ (evenRootMask_signed a)

theorem rootModMask_fibre (M : ℕ) (ho : Odd N) (hsq : Squarefree N) (p : ℕ)
    (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
    ∑ l : Fin p,rootModMask M (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  have h := congrArg (fun z : ℤ=>(z:ZMod M)) (evenRootMask_fibre ho hsq p hp hd a)
  simpa only [rootModMask,Int.cast_sum,Int.cast_zero] using h

#print axioms evenRootMask_reflect
#print axioms evenRootMask_signed
#print axioms evenRootMask_fibre
#print axioms rootModMask_unit
#print axioms rootModMask_fibre
end CyclePilotEvenRoot

