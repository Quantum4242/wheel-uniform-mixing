import CyclePilotTupleLabel

/-! The arbitrary-list decoder is supplied its top label
unconditionally, either same-size or strictly smaller. -/
noncomputable section
namespace CyclePilotTuple
open Finset
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

/-- Top m dominates every lower prime and is strictly below r.
Only Bertrand's ordinary prime-gap theorem is used. -/
theorem choose_top_all (r : PrimeNat) (hr5 : 5≤r.val) (lo : List PrimeNat)
    (hr : ∀ p∈lo,p.val<r.val) :
    ∃ m : PrimeNat,m.val<r.val ∧ (r.val+1)/2≤m.val ∧ ∀ p∈lo,p.val≤m.val := by
  induction lo with
  | nil =>
    obtain ⟨m,hm,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul ((r.val-1)/2) (by omega)
    refine ⟨⟨m,hm⟩,?_,?_,by simp⟩
    · change m<r.val
      omega
    · change (r.val+1)/2 ≤ m
      omega
  | cons p lo ih =>
    obtain ⟨m,hmr,hmcard,hmlo⟩ := ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq))
    by_cases hpm : p.val≤m.val
    · exact ⟨m,hmr,hmcard,by intro q hq; rcases List.mem_cons.mp hq with rfl|h; exact hpm; exact hmlo q h⟩
    · refine ⟨p,hr p (List.mem_cons_self ..),by omega,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact le_rfl
      · exact (hmlo q h).trans (by omega)

private theorem top_g (r m : PrimeNat) (hr5 : 5≤r.val)
    (hmr : m.val<r.val) (hmcard : (r.val+1)/2≤m.val) :
    ∃ g : ZMod r.val→ZMod m.val,(∑ x,g x)=0 ∧
      ∀ x y,g x=g y ↔ x=y ∨ x= -y := by
  have hchar : ringChar (ZMod r.val)≠2 := by rw [ringChar.eq (ZMod r.val) r.val]; omega
  have hunit : (r.val:ZMod m.val)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff r.val m.val).1 he
    rcases (Nat.dvd_prime r.property).1 hd with he|he
    · exact m.property.ne_one he
    · omega
  exact CyclePilotReflectionAxis.exists_top hchar (by simpa using hmcard) (by simpa using hunit)

/-- Same-size real label G, needed for general prime-power residue
lifting. No cyclic top label premise; use x² at largest prime. -/
theorem label_same (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr5 : 5≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀ p∈lo,p.val<r.val) :
    ∃ G : Tuple (lo++[r])→Tuple (lo++[r]),
      Harmonic (lo++[r]) G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg (lo++[r]) y := by
  obtain ⟨hgs,hg⟩ := CyclePilotReflectionAxis.top_same (Q := ZMod r.val) (by simpa using hr5)
  exact label_from_top r r lo hlo hr5 horder (fun p hp=>(hr p hp).le) hr
    (fun x=>x^2) hgs hg

/-- Strict smaller label G for every ordered list of distinct prime
factors ≥5, without a top-label or prime-gap premise. -/
theorem label_strict (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr5 : 5≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀ p∈lo,p.val<r.val) :
    ∃ m : PrimeNat, Fintype.card (Tuple (lo++[m])) < Fintype.card (Tuple (lo++[r])) ∧
      ∃ G : Tuple (lo++[r])→Tuple (lo++[m]),
        Harmonic (lo++[r]) G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg (lo++[r]) y := by
  obtain ⟨m,hmr,hmcard,hmlo⟩ := choose_top_all r hr5 lo hr
  obtain ⟨g,hgs,hg⟩ := top_g r m hr5 hmr hmcard
  refine ⟨m,?_,label_from_top r m lo hlo hr5 horder hmlo hr g hgs hg⟩
  simp only [card_tuple,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  apply Nat.mul_lt_mul_of_pos_left hmr
  induction lo with
  | nil => decide
  | cons p lo ih =>
    change 0<p.val*(lo.map Subtype.val).prod
    exact Nat.mul_pos p.property.pos (ih (fun q hq=>hlo q (List.mem_cons_of_mem _ hq))
      (List.pairwise_cons.mp horder).2 (fun q hq=>hr q (List.mem_cons_of_mem _ hq))
      (fun q hq=>hmlo q (List.mem_cons_of_mem _ hq)))

#print axioms choose_top_all
#print axioms label_same
#print axioms label_strict
end CyclePilotTuple
