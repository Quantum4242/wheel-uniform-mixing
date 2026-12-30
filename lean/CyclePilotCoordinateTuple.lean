import CyclePilotPrimeList
import CyclePilotTupleBridge

/-! Canonical prime-axis coordinates and ordered nested tuples are
actually equivalent, including negation and each harmonic coordinate. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotPrimeList
open CyclePilotAxis CyclePilotTuple CyclePilotFullRootLabel
variable {N : ℕ} [NeZero N]

def extendCoordinates (x : Coordinates N) : PrimeFunction :=
  fun p => if h : p.val ∈ N.primeFactors then x ⟨p.val,h⟩ else 0

def packCoordinates (x : Coordinates N) : Tuple (orderedPrimes N) :=
  pack (orderedPrimes N) (extendCoordinates x)

def unpackCoordinates (x : Tuple (orderedPrimes N)) : Coordinates N :=
  fun i => unpack (orderedPrimes N) x (primeEmbed N i)

theorem extend_at (x : Coordinates N) (i : PrimeAxis N) :
    extendCoordinates x (primeEmbed N i)=x i := by
  change (if h : i.val∈N.primeFactors then x ⟨i.val,h⟩ else 0)=x i
  rw [dite_eq_left i.property]

theorem embed_mem (i : PrimeAxis N) : primeEmbed N i∈orderedPrimes N :=
  (prime_mem N _).mpr (primeAxis_dvd i)

theorem unpack_pack_coordinates (x : Coordinates N) :
    unpackCoordinates (packCoordinates x)=x := by
  funext i
  rw [unpackCoordinates,packCoordinates,unpack_pack_of_mem _ _ _ (embed_mem i),extend_at]

theorem pack_unpack_coordinates (x : Tuple (orderedPrimes N)) :
    packCoordinates (unpackCoordinates x)=x := by
  rw [packCoordinates]
  calc
    _ = pack (orderedPrimes N) (unpack (orderedPrimes N) x) := ?_
    _ = x := pack_unpack _ (ordered_nodup N) x
  apply pack_congr
  intro p hp
  have hm : p.val∈N.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (NeZero.ne N)).mpr ⟨p.property,(prime_mem N p).mp hp⟩
  rw [extendCoordinates,dite_eq_left hm]
  rfl

def coordinateEquiv : Coordinates N ≃ Tuple (orderedPrimes N) :=
  ⟨packCoordinates, unpackCoordinates, unpack_pack_coordinates, pack_unpack_coordinates⟩

theorem pack_coordinate_neg (x : Coordinates N) :
    packCoordinates (fun i=> -x i)=neg _ (packCoordinates x) := by
  rw [packCoordinates,packCoordinates,← pack_neg]
  apply pack_congr
  intro p hp
  have hm : p.val∈N.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (NeZero.ne N)).mpr ⟨p.property,(prime_mem N p).mp hp⟩
  simp [extendCoordinates,hm]

def unpackCoordinateHom : Tuple (orderedPrimes N) →+ Coordinates N where
  toFun := unpackCoordinates
  map_zero' := funext (fun i=>unpack_zero _ (primeEmbed N i))
  map_add' _ _ := funext (fun i=>unpack_add _ _ _ (primeEmbed N i))

theorem pack_coordinate_update (x : Coordinates N) (i : PrimeAxis N)
    (a : ZMod i.val) :
    packCoordinates (Function.update x i a)=
      pack (orderedPrimes N) (Function.update (extendCoordinates x) (primeEmbed N i) a) := by
  rw [packCoordinates]
  apply pack_congr
  intro p hp
  have hm : p.val∈N.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (NeZero.ne N)).mpr ⟨p.property,(prime_mem N p).mp hp⟩
  let j : PrimeAxis N := ⟨p.val,hm⟩
  change extendCoordinates (Function.update x i a) (primeEmbed N j)=
    Function.update (extendCoordinates x) (primeEmbed N i) a (primeEmbed N j)
  rw [extend_at]
  by_cases h : j=i
  · rw [h,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne (fun he=>h ((primeEmbed N).injective he)),extend_at]

theorem harmonic_coordinates {F : Type*} [AddCommMonoid F]
    (G : Tuple (orderedPrimes N)→F) (hf : Harmonic _ G) (x : Coordinates N)
    (i : PrimeAxis N) : ∑ a : ZMod i.val,G (packCoordinates (Function.update x i a))=0 := by
  simp_rw [pack_coordinate_update]
  exact harmonic_update _ (ordered_nodup N) G hf _ _ (embed_mem i)

theorem reflect_coordinates {F : Type*} (G : Tuple (orderedPrimes N)→F)
    (hG : ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) (x y : Coordinates N) :
    G (packCoordinates x)=G (packCoordinates y) ↔ y=x ∨ y=(fun i=> -x i) := by
  rw [hG,← pack_coordinate_neg]
  constructor
  · rintro (h|h)
    · exact Or.inl ((coordinateEquiv (N:=N)).injective h).symm
    · have he := (coordinateEquiv (N:=N)).injective h
      right
      funext i
      rw [he,_root_.neg_neg]
  · rintro (h|h)
    · subst y; exact Or.inl rfl
    · rw [h]
      right
      congr
      funext i
      simp

#print axioms coordinateEquiv
#print axioms pack_coordinate_neg
#print axioms unpackCoordinateHom
#print axioms pack_coordinate_update
#print axioms harmonic_coordinates
#print axioms reflect_coordinates
end CyclePilotPrimeList
