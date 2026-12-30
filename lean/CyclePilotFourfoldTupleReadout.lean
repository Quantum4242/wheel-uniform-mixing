import CyclePilotFourfoldMixedLift
import CyclePilotSignedTuple
import CyclePilotTernaryRadical

/-! Physical tuple transport and unconditional large mixed root construction. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotTuple
open CyclePilotProductCharacters AddChar
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
def tupleChar : (ps : List PrimeNat)→Tuple ps→AddChar (Tuple ps) Circle
  | [],_ => 1
  | p::ps,a => prodChar (cyclicChar p.val) (tupleChar ps) a

theorem tupleChar_sym (ps : List PrimeNat) (a x : Tuple ps) :
    tupleChar ps a x=tupleChar ps x a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact prodChar_sym (cyclicChar p.val) (tupleChar ps) (cyclicChar_sym p.val) ih a x

theorem tupleChar_sep (ps : List PrimeNat) (x : Tuple ps) (hx : x≠0) :
    ∃ a,tupleChar ps a x≠1 := by
  induction ps with
  | nil => exact False.elim (hx (Subsingleton.elim (α:=Unit) _ _))
  | cons p ps ih =>
    exact prodChar_sep (cyclicChar p.val) (tupleChar ps) (cyclicChar_sym p.val)
      (tupleChar_sym ps) (cyclicChar_sep p.val) ih x hx

theorem tuple_no_two_torsion (ps : List PrimeNat) (hp : ∀p∈ps,3≤p.val)
    (x : Tuple ps) (hx : x= -x) : x=0 := by
  induction ps with
  | nil => exact Subsingleton.elim (α:=Unit) _ _
  | cons p ps ih =>
    apply Prod.ext
    · have h := congrArg (fun z : Tuple (p::ps)=>z.1) hx
      change x.1 = -x.1 at h
      letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
      have h2 : (2:ZMod p.val)≠0 := by
        intro he
        have hd := (ZMod.natCast_eq_zero_iff 2 p.val).1 (by simpa using he)
        have h3 := hp p (List.mem_cons_self ..)
        have hle := Nat.le_of_dvd (by decide : 0<2) hd
        omega
      have hz : (2:ZMod p.val)*x.1=0 := by linear_combination h
      exact (mul_eq_zero.mp hz).resolve_left h2
    · exact ih (fun q hq=>hp q (List.mem_cons_of_mem _ hq)) x.2
        (congrArg (fun z:Tuple (p::ps)=>z.2) hx)

end CyclePilotTuple

namespace CyclePilotPrimeList
open CyclePilotTuple CyclePilotAxis CyclePilotFullRootLabel CyclePilotRadical CyclePilotFourfoldSectorUAM
variable {N M : ℕ} [NeZero N] [NeZero M] [NeZero (M*N)] [NeZero (4*(M*N))]

/-- Any tuple labels satisfying the finite hypotheses induce actual
reflected/canonical cyclic root labels. -/
theorem finiteUniform_fourfold_tuple
    (hN : 3≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (ps : List PrimeNat)
    (hFc : 1<Fintype.card (Tuple ps)) (hFn : Fintype.card (Tuple ps)<2*N-1)
    (G U : Tuple (orderedPrimes N)→Tuple ps)
    (V : Tuple (orderedPrimes N)→Tuple (orderedPrimes N))
    (hG : Harmonic _ G) (hGi : ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y)
    (hGneg : ∀ x y,G x≠ -G y)
    (hU : Harmonic _ U) (hUi : Function.Injective U) (hUr : ∀ x,U (neg _ x)=-U x)
    (hV : Harmonic _ V) (hVi : Function.Injective V) (hVr : ∀ x,V (neg _ x)=-V x) :
    residueLaw (4*(M*N)) := by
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
  apply finiteUniform_fourfold_root hN hoN hsq hoM hcover hFc hFn hSc
    (tupleChar ps) (tupleChar (orderedPrimes N))
    (tupleChar_sym _) (tupleChar_sym _) (tupleChar_sep _) (tupleChar_sep _)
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

#print axioms CyclePilotTuple.tuple_no_two_torsion
#print axioms finiteUniform_fourfold_tuple
end CyclePilotPrimeList

