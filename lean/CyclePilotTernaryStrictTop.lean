import CyclePilotTernaryTupleStrict
import CyclePilotStrongBertrand

/-! The actual strengthened prime interval removes the remaining
numeric premise in the strict ternary arbitrary-list label. -/
noncomputable section
namespace CyclePilotTuple

theorem label_ternary_strict (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val) :
    ∃ m : PrimeNat,Fintype.card (Tuple (three::(lo++[m])))<Fintype.card (Tuple (three::(lo++[r]))) ∧
      ∃ G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[m])),
        Harmonic (three::(lo++[r])) G ∧
          ∀ x y,G x=G y ↔ x=y ∨ x=neg (three::(lo++[r])) y := by
  obtain ⟨m,hm,h1,h2⟩ := CyclePilotStrongBertrand.for_prime r.val r.property hr7
  exact label_ternary_strict_from_interval r lo hlo hr7 horder hr ⟨⟨m,hm⟩,h1,h2⟩

#print axioms label_ternary_strict
end CyclePilotTuple
