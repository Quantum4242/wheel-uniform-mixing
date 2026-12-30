import CyclePilotCompactEightfoldPhysical
import CyclePilotSignedTuple
import CyclePilotTernaryRadical

/-! Canonical tuple-to-root transport for compact marked cosine labels.
The signed cosine projection itself need not be injective. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotCompactEightfold
open CyclePilotAxis CyclePilotTuple CyclePilotPrimeList CyclePilotFullRootLabel
variable {N : ℕ} [NeZero N]

def actualTuple (ps : List PrimeNat) (ho : Odd N) (hsq : Squarefree N)
    (C : Tuple (orderedPrimes N)→Tuple ps×ZMod 3)
    (U : Tuple (orderedPrimes N)→Tuple ps)
    (V : Tuple (orderedPrimes N)→Tuple (orderedPrimes N))
    (hC : Harmonic _ C) (hCi : ∀ x y,C x=C y ↔ x=y ∨ x=neg _ y)
    (hCn : ∀ x y,C x≠ -C y) (hCm : ∀ x,(C x).2≠0)
    (hU : Harmonic _ U) (hUi : Function.Injective U) (hUr : ∀ x,U (neg _ x)=-U x)
    (hV : Harmonic _ V) (hVi : Function.Injective V) (hVr : ∀ x,V (neg _ x)=-V x)
    (hp3 : ∀ p∈ps,3≤p.val) :
    RootData N (Tuple ps) (Tuple (orderedPrimes N)) := by
  classical
  let c : Coordinates N→Tuple ps×ZMod 3 := fun x=>C (packCoordinates x)
  let u : Coordinates N→Tuple ps := fun x=>U (packCoordinates x)
  let v : Coordinates N→Tuple (orderedPrimes N) := fun x=>V (packCoordinates x)
  have hc (x y : Coordinates N) : c x=c y ↔ y=x ∨ y=(fun i=> -x i) :=
    reflect_coordinates C hCi x y
  have hu := hUi.comp (coordinateEquiv (N:=N)).injective
  have hv := hVi.comp (coordinateEquiv (N:=N)).injective
  have haxis := axisPoint_injective_squarefree primeAxis_dvd hsq (primeAxis_cover (N:=N))
  have hU0 : u (primeCoordinates (0:ZMod N))=0 := by
    apply tuple_no_two_torsion _ hp3
    have hh := hUr (packCoordinates (primeCoordinates (0:ZMod N)))
    rw [← pack_coordinate_neg] at hh
    change U (packCoordinates (fun i=> -axisPoint primeAxis_dvd (0:ZMod N) i)) = -U (packCoordinates (primeCoordinates 0)) at hh
    rw [← axisPoint_neg] at hh
    simpa only [_root_.neg_zero,u,primeCoordinates] using hh
  refine {
    C := fun a=>c (primeCoordinates a)
    U := fun a=>u (primeCoordinates a)
    V := fun a=>v (primeCoordinates a)
    Cr := ?_
    Ce := axis_label_reflection_injective primeAxis_dvd hsq primeAxis_cover c (fun x y h=>(hc x y).mp h)
    Cn := fun _ _=>hCn _ _
    Cm := fun _=>hCm _
    Ur := ?_
    Ui := hu.comp haxis
    U0 := hU0
    Vr := ?_
    Vi := hv.comp haxis
    Cf := ?_
    Uf := ?_
    Vf := ?_
  }
  · intro a
    change c (axisPoint primeAxis_dvd (-a))=c (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg]
    exact (hc _ _).mpr (Or.inr (by funext i; simp))
  · intro a
    change U (packCoordinates (axisPoint primeAxis_dvd (-a)))=_
    rw [axisPoint_neg,pack_coordinate_neg,hUr]
    rfl
  · intro a
    change V (packCoordinates (axisPoint primeAxis_dvd (-a)))=_
    rw [axisPoint_neg,pack_coordinate_neg,hVr]
    rfl
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) c
      (harmonic_coordinates C hC) i a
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

/-- Any full signed cosine tuple can be equipped with the harmonic
nonzero ternary marker. The marked construction above is more general. -/
theorem marked_of_signed (ps qs : List PrimeNat)
    (hps : ∀ p∈ps,3≤p.val) (G : Tuple ps→Tuple qs)
    (hG : Harmonic _ G) (hGi : ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y)
    (hGn : ∀ x y,G x≠ -G y) :
    ∃ C : Tuple ps→Tuple qs×ZMod 3,
      Harmonic _ C ∧ (∀ x y,C x=C y ↔ x=y ∨ x=neg _ y) ∧
      (∀ x y,C x≠ -C y) ∧ ∀ x,(C x).2≠0 := by
  let W := tupleEvenMask (ZMod 3) ps
  let C : Tuple ps→Tuple qs×ZMod 3 := fun x=>(G x,W x)
  refine ⟨C,harmonic_pair _ _ _ hG (tupleEvenMask_harmonic _ _ hps),?_,?_,?_⟩
  · intro x y
    constructor
    · intro h
      exact (hGi x y).mp (congrArg Prod.fst h)
    · rintro (rfl|rfl)
      · rfl
      · apply Prod.ext
        · exact (hGi _ _).mpr (Or.inr rfl)
        · exact tupleEvenMask_reflect _ _ _
  · intro x y h
    exact hGn x y (congrArg Prod.fst h)
  · exact tupleEvenMask_unit (ZMod 3) (by decide) ps

#print axioms actualTuple
#print axioms marked_of_signed
end CyclePilotCompactEightfold

