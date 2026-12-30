import WheelFourfoldMixedRoot
import CyclePilotFourfoldTupleReadout
import CyclePilotFourfoldRoot15
open scoped BigOperators
noncomputable section
namespace CyclePilotPrimeList
open WheelOddFamilies WheelFourfoldMixedRoot CyclePilotTuple CyclePilotAxis CyclePilotFullRootLabel CyclePilotRadical CyclePilotFourfoldSectorUAM
variable {N M : ℕ} [NeZero N] [NeZero M] [NeZero (M*N)] [NeZero (4*(M*N))]
theorem tuple_late
    (hN : 7≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (ps : List PrimeNat)
    (hFc : 1<Fintype.card (Tuple ps)) (hFn : Fintype.card (Tuple ps)<2*N-2) (hFo:Odd (Fintype.card (Tuple ps)))
    (G U : Tuple (orderedPrimes N)→Tuple ps)
    (V : Tuple (orderedPrimes N)→Tuple (orderedPrimes N))
    (hG : Harmonic _ G) (hGi : ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y)
    (hGneg : ∀ x y,G x≠ -G y)
    (hU : Harmonic _ U) (hUi : Function.Injective U) (hUr : ∀ x,U (neg _ x)=-U x)
    (hV : Harmonic _ V) (hVi : Function.Injective V) (hVr : ∀ x,V (neg _ x)=-V x) :
    ∀ B0:ℝ,0≤B0→lateLaw (4*(M*N)) B0 := by
  classical
  let g : Coordinates N→Tuple ps := fun x=>G (packCoordinates x)
  let u : Coordinates N→Tuple ps := fun x=>U (packCoordinates x)
  let v : Coordinates N→Tuple (orderedPrimes N) := fun x=>V (packCoordinates x)
  have hgc (x y : Coordinates N) : g x=g y ↔ y=x ∨ y=(fun i=> -x i) :=
    reflect_coordinates G hGi x y
  have hu : Function.Injective u := hUi.comp (coordinateEquiv (N:=N)).injective
  have hv : Function.Injective v := hVi.comp (coordinateEquiv (N:=N)).injective
  have haxis := axisPoint_injective_squarefree primeAxis_dvd hsq (primeAxis_cover (N:=N))
  have hV0 : v (primeCoordinates (0:ZMod N))=0 := by
    apply tuple_no_two_torsion
    · intro p hp
      exact odd_prime_divisor_ge_three hoN p ((prime_mem N p).mp hp)
    · have hh := hVr (packCoordinates (primeCoordinates (0:ZMod N)))
      rw [← pack_coordinate_neg] at hh
      change V (packCoordinates (fun i=> -axisPoint primeAxis_dvd (0:ZMod N) i)) = -V (packCoordinates (primeCoordinates 0)) at hh
      rw [← axisPoint_neg] at hh
      simpa only [_root_.neg_zero,v,primeCoordinates] using hh
  have hSc := (card_tuple (orderedPrimes N)).trans (ordered_product N hsq)
  apply root_late hN hoN hsq hoM hcover hFc hFn hFo hSc
    (fun a=>g (primeCoordinates a)) (fun a=>u (primeCoordinates a)) (fun a=>v (primeCoordinates a))
  · intro a
    change g (axisPoint primeAxis_dvd (-a))=g (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg]
    exact (hgc _ _).mpr (Or.inr (by funext i; simp))
  · intro a c
    exact hGneg _ _
  · exact axis_label_reflection_injective primeAxis_dvd hsq primeAxis_cover g (fun x y h=>(hgc x y).mp h)
  · intro a
    change U (packCoordinates (axisPoint primeAxis_dvd (-a)))=_
    rw [axisPoint_neg,pack_coordinate_neg,hUr]
    rfl
  · exact hu.comp haxis
  · intro a
    change V (packCoordinates (axisPoint primeAxis_dvd (-a)))=_
    rw [axisPoint_neg,pack_coordinate_neg,hVr]
    rfl
  · exact hv.comp haxis
  · exact hV0
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) g
      (harmonic_coordinates G hG) i a
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) u
      (harmonic_coordinates U hU) i a
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) v
      (harmonic_coordinates V hV) i a


#print axioms tuple_late
end CyclePilotPrimeList

namespace CyclePilotSmallSigned
open WheelOddFamilies WheelFourfoldMixedRoot
 theorem root15_late (M : ℕ) [NeZero M] [NeZero (M*15)] [NeZero (4*(M*15))]
    (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*15 → p∣15) :
    ∀ B0:ℝ,0≤B0→lateLaw (4*(M*15)) B0 := by
  exact root_late (N:=15) (M:=M) (by decide) (by decide) (by
      change Squarefree (3*5)
      rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 5)]
      exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩) hoM hcover
    (by decide : 1<Fintype.card F) (by decide : Fintype.card F<2*15-2) (by decide : Odd (Fintype.card F)) (by decide : Fintype.card S=15)
    G15 U15 V15 G15_reflect G15_neg G15_sep U15_reflect U15_inj V15_reflect V15_inj V15_zero
    G15_fibre U15_fibre V15_fibre
#print axioms root15_late
end CyclePilotSmallSigned
