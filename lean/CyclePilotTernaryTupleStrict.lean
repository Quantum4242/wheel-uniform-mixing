import CyclePilotTernaryGeneralTop
import CyclePilotTernaryTupleSame

/-! Strict-smaller ternary label for arbitrary ordered upper prime
list, from the numerical top-prime inequalities alone. -/
noncomputable section
namespace CyclePilotTuple
open Finset
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

/-- Supplied strict prime-gap choice m, all upper lower factors≤m.
No additional label, omitted set, or mask assumptions. -/
theorem label_ternary_strict_given (r m : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val))
    (hr : ∀p∈lo,p.val<r.val) (hmlo : ∀p∈lo,p.val≤m.val)
    (hmr : m.val<r.val) (hgap : (r.val+1)/2<m.val) :
    ∃ G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[m])),
      Harmonic (three::(lo++[r])) G ∧
        ∀ x y,G x=G y ↔ x=y ∨ x=neg (three::(lo++[r])) y := by
  have hm5 : 5≤m.val := by omega
  obtain ⟨h,hh⟩ := m.property.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := r.property.odd_of_ne_two (by omega)
  let k := m.val-(r.val+1)/2
  have hk : 1≤k := by dsimp [k]; omega
  have hkh : k≤h := by dsimp [k]; omega
  have hchar : ringChar (ZMod r.val)≠2 := by rw [ringChar.eq (ZMod r.val) r.val]; omega
  obtain ⟨g,hg0,hg1,hgs,hg⟩ := CyclePilotTernaryGeneral.special_top_general
    (M := m.val) (Q := ZMod r.val) h k (by omega) hk hkh hh hchar
    (by rw [ZMod.card]; dsimp [k]; omega)
  have hgavoid (x : ZMod r.val) : g 0≠(-2:ℤ) • g x := by
    intro he
    have he' : (-2:ZMod m.val)*1=(-2)*g x := by simpa [hg0,zsmul_eq_mul] using he
    exact hg1 x ((CyclePilotTernary.cancel_neg_two (h+1) (by omega) (by omega : m.val=2*(h+1)-1)) he').symm
  obtain ⟨U,hUh,hUi,hUa⟩ := label_from_top_avoid r m lo hlo (by omega) horder hmlo hr g hgs hg hgavoid
  have hpall : ∀ p∈lo++[r],5≤p.val := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact hlo p h
    · simp only [List.mem_singleton] at h
      subst p
      omega
  have hpall' : ∀ p∈lo++[m],3≤p.val := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · have := hlo p h
      omega
    · simp only [List.mem_singleton] at h
      subst p
      omega
  obtain ⟨L,hL,hLf,hLu⟩ := CyclePilotTernaryRepair.tuple_repair (lo++[r])
    hpall U hUh hUi (negTwo_inj _ hpall') hUa
  let G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[m])) := fun x=>L x.1 x.2
  refine ⟨G,⟨hLf,hLu⟩,?_⟩
  intro x y
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change L a x=L b y ↔ ((a,x):ZMod 3×Tuple (lo++[r]))=(b,y) ∨
    ((a,x):ZMod 3×Tuple (lo++[r]))=(-b,neg (lo++[r]) y)
  constructor
  · intro he
    rcases (hL a b x y).1 he with h|h
    · exact Or.inl (Prod.ext h.1 h.2)
    · exact Or.inr (Prod.ext h.1 h.2)
  · rintro (h|h)
    · exact (hL a b x y).2 (Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
    · exact (hL a b x y).2 (Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)

/-- The supplied prime interval witness dominates lower primes by
repeatedly taking the larger prime, preserving strict gap. -/
theorem choose_ternary_top (r : PrimeNat) (lo : List PrimeNat)
    (hr : ∀p∈lo,p.val<r.val)
    (hgap : ∃ m : PrimeNat, (r.val+1)/2<m.val ∧ m.val<r.val) :
    ∃ m : PrimeNat, (r.val+1)/2<m.val ∧ m.val<r.val ∧ ∀p∈lo,p.val≤m.val := by
  induction lo with
  | nil =>
    obtain ⟨m,hm1,hm2⟩ := hgap
    exact ⟨m,hm1,hm2,by simp⟩
  | cons p lo ih =>
    obtain ⟨m,hm1,hm2,hmlo⟩ := ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq))
    by_cases hpm : p.val≤m.val
    · exact ⟨m,hm1,hm2,by intro q hq; rcases List.mem_cons.mp hq with rfl|h; exact hpm; exact hmlo q h⟩
    · refine ⟨p,by omega,hr p (List.mem_cons_self ..),?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact le_rfl
      · exact (hmlo q h).trans (by omega)

/-- Strict-smaller ternary label from the strengthened prime interval.
The latter is the only numeric existence premise; the separately
checked StrongBertrand theorem supplies it for every prime r≥7. -/
theorem label_ternary_strict_from_interval (r : PrimeNat) (lo : List PrimeNat)
    (hlo : ∀p∈lo,5≤p.val) (hr7 : 7≤r.val)
    (horder : lo.Pairwise (fun p q=>p.val<q.val)) (hr : ∀p∈lo,p.val<r.val)
    (hgap : ∃ m : PrimeNat,(r.val+1)/2<m.val ∧ m.val<r.val) :
    ∃ m : PrimeNat,Fintype.card (Tuple (three::(lo++[m])))<Fintype.card (Tuple (three::(lo++[r]))) ∧
      ∃ G : Tuple (three::(lo++[r]))→Tuple (three::(lo++[m])),
        Harmonic (three::(lo++[r])) G ∧
          ∀ x y,G x=G y ↔ x=y ∨ x=neg (three::(lo++[r])) y := by
  obtain ⟨m,hm1,hmr,hmlo⟩ := choose_ternary_top r lo hr hgap
  refine ⟨m,?_,label_ternary_strict_given r m lo hlo hr7 horder hr hmlo hmr hm1⟩
  simp only [card_tuple,List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mul_one]
  apply Nat.mul_lt_mul_of_pos_left
  · apply Nat.mul_lt_mul_of_pos_left hmr
    induction lo with
    | nil => decide
    | cons p lo ih =>
      change 0<p.val*(lo.map Subtype.val).prod
      exact Nat.mul_pos p.property.pos (ih (fun q hq=>hlo q (List.mem_cons_of_mem _ hq))
        (List.pairwise_cons.mp horder).2 (fun q hq=>hr q (List.mem_cons_of_mem _ hq))
        (fun q hq=>hmlo q (List.mem_cons_of_mem _ hq)))
  · decide

#print axioms label_ternary_strict_given
#print axioms choose_ternary_top
#print axioms label_ternary_strict_from_interval
end CyclePilotTuple
