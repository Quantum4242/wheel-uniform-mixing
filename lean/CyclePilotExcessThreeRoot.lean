import CyclePilotExcessThree
import CyclePilotAllOddSquarefree
import CyclePilotTernaryDelayedTuple

/-! End-to-end excess-three odd mixed cycles whose largest prime≥7. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotPrimeList
open CyclePilotAxis CyclePilotTuple CyclePilotFullRootLabel CyclePilotRadical CyclePilotResidueBlock
variable {N : ℕ} [NeZero N]

theorem finiteUniform_excess_three_mixed_root
    [NeZero (3*N)] (hn : 1<N) (ho : Odd N) (hsq : Squarefree N)
    (h3 : 3∣N) (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 7≤p) :
    residueLaw (3*N) := by
  classical
  obtain ⟨lo,r,he,hlo,hr,hord,hlt⟩ := ordered_ternary_split ho h3
    (by obtain ⟨p,hp,hd,h7⟩:=hother; exact ⟨p,hp,hd,by omega⟩)
  have hr7 : 7≤r.val := by
    obtain ⟨p,hp,hd,h7⟩ := hother
    have hmem : (⟨p,hp⟩ : PrimeNat)∈orderedPrimes N := (prime_mem N _).mpr hd
    rw [he] at hmem
    rcases List.mem_cons.mp hmem with h|h
    · have hh := congrArg Subtype.val h
      change p=3 at hh
      omega
    · rcases List.mem_append.mp h with h|h
      · have hh := hlt _ h
        change p<r.val at hh
        omega
      · have hh := congrArg Subtype.val (List.mem_singleton.mp h)
        change p=r.val at hh
        omega
  have hc : Fintype.card (Tuple (orderedPrimes N))=N :=
    (card_tuple _).trans (ordered_product N hsq)
  have h : ∃ ps : List PrimeNat, 1<Fintype.card (Tuple ps) ∧
      Fintype.card (Tuple ps)<N ∧
      (∃ G : Tuple (orderedPrimes N)→Tuple ps,
        Harmonic _ G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) ∧
      ∃ J : Tuple (orderedPrimes N)→Tuple ps×ZMod 3,
        Harmonic _ J ∧ Function.Injective J ∧ ∀ x,(J x).2≠0 := by
    rw [he] at hc ⊢
    obtain ⟨m0,hm0,hm1,hm2⟩ := CyclePilotStrongBertrand.for_prime r.val r.property hr7
    obtain ⟨m,hm3,hmr,hmlo⟩ := choose_ternary_top r lo hlt ⟨⟨m0,hm0⟩,hm1,hm2⟩
    refine ⟨three::(lo++[m]),tuple_card_last_gt_one (three::lo) m,?_,
      label_ternary_strict_given r m lo hlo hr7 hord hlt hmlo hmr hm3,
      label_ternary_delayed_given r m lo hlo hr7 hord hlt hmlo hmr hm3⟩
    rw [← hc]
    simp only [card_tuple,List.map_cons,List.prod_cons,List.map_append,List.prod_append,
      List.map_nil,List.prod_nil,mul_one]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hmr (tuple_length_positive lo)) (by decide)
  obtain ⟨ps,hm,hmn,⟨G,hG,hGi⟩,J,hJ,hJi,hJu⟩ := h
  let g : Coordinates N→Tuple ps := fun x=>G (packCoordinates x)
  let j : Coordinates N→Tuple ps×ZMod 3 := fun x=>J (packCoordinates x)
  have hinj (x y : Coordinates N) : g x=g y ↔ y=x ∨ y=(fun i=> -x i) :=
    reflect_coordinates G hGi x y
  exact finiteUniform_excess_three_coordinates hn ho hsq h3 hm hmn g j
    (fun x=>(hinj _ _).mpr (Or.inr (by funext i; simp)))
    (fun x y h=>(hinj x y).mp h)
    (hJi.comp (coordinateEquiv (N:=N)).injective) (fun x=>hJu _)
    (harmonic_coordinates G hG) (harmonic_coordinates J hJ)

theorem finiteUniform_ternary_excess_three
    (hn : 1<N) (ho : Odd N) (h3 : 3∣N) (hM : excess N=3)
    (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 7≤p) :
    residueLaw N := by
  have hprod := excess_mul_radical N
  rw [hM] at hprod
  letI : NeZero (3*radical N) := ⟨hprod.symm ▸ NeZero.ne N⟩
  obtain ⟨p,hp,hd,h7⟩ := hother
  exact residueLaw_congr hprod (finiteUniform_excess_three_mixed_root (radical_gt_one hn)
    (radical_odd ho) (radical_squarefree N) (radical_prime_cover (NeZero.ne N) (by decide) h3)
    ⟨p,hp,radical_prime_cover (NeZero.ne N) hp hd,h7⟩)

#print axioms finiteUniform_excess_three_mixed_root
#print axioms finiteUniform_ternary_excess_three
end CyclePilotPrimeList

