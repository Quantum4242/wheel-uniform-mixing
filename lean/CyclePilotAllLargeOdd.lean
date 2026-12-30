import CyclePilotCoordinateTuple

/-! Physical odd-cycle UAM for arbitrary distinct prime lists and all
mixed exponents when every prime factor is at least five. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotPrimeList
open CyclePilotAxis CyclePilotTuple CyclePilotFullRootLabel CyclePilotRadical
variable {N : ℕ} [NeZero N]

theorem tuple_length_positive (lo : List PrimeNat) :
    0 < (lo.map Subtype.val).prod := by
  induction lo with
  | nil => decide
  | cons p ps ih =>
    change 0 < p.val*(ps.map Subtype.val).prod
    exact Nat.mul_pos p.property.pos ih

theorem tuple_card_last_gt_one (lo : List PrimeNat) (m : PrimeNat) :
    1 < Fintype.card (Tuple (lo++[m])) := by
  simp only [card_tuple,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have := tuple_length_positive lo
  have := m.property.two_le
  nlinarith

theorem same_coordinate_label (hn : 1 < N)
    (hmin : ∀ p : ℕ,Nat.Prime p → p∣N → 5≤p) :
    ∃ G : Coordinates N→Coordinates N,
      (∀x,G (fun i=> -x i)=G x) ∧
      (∀ x y,G x=G y → y=x ∨ y=(fun i=> -x i)) ∧
      ∀ x i,∑ a : ZMod i.val,G (Function.update x i a)=0 := by
  obtain ⟨lo,r,he,hord,hlt⟩ := ordered_split N hn
  have hlo : ∀ p∈lo,5≤p.val := fun p hp =>
    hmin p.val p.property ((prime_mem N p).mp (he ▸ List.mem_append_left [r] hp))
  have hr : 5≤r.val := hmin r.val r.property
    ((prime_mem N r).mp (he ▸ List.mem_append_right lo (by simp)))
  have h : ∃ G : Tuple (orderedPrimes N)→Tuple (orderedPrimes N),
      Harmonic _ G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y := by
    rw [he]
    exact label_same r lo hlo hr hord hlt
  obtain ⟨U,hU,hi⟩ := h
  let G := fun x => unpackCoordinates (U (packCoordinates x))
  have hG (x y : Coordinates N) : G x=G y ↔ y=x ∨ y=(fun i=> -x i) := by
    change (coordinateEquiv (N:=N)).symm (U (packCoordinates x))=(coordinateEquiv (N:=N)).symm (U (packCoordinates y)) ↔ _
    rw [(coordinateEquiv (N:=N)).symm.injective.eq_iff]
    exact reflect_coordinates U hi x y
  refine ⟨G,?_,fun x y h=> (hG x y).mp h,?_⟩
  · intro x
    exact (hG _ _).mpr (Or.inr (by funext i; simp))
  · intro x i
    change (∑ a : ZMod i.val,unpackCoordinateHom (U (packCoordinates (Function.update x i a))))=0
    rw [← map_sum,harmonic_coordinates U hU, map_zero]

theorem finiteUniform_all_large_prime_squarefree (hn : 1 < N) (ho : Odd N)
    (hsq : Squarefree N) (hmin : ∀ p : ℕ,Nat.Prime p → p∣N → 5≤p) :
    residueLaw N := by
  classical
  obtain ⟨lo,r,he,hord,hlt⟩ := ordered_split N hn
  have hp (p : PrimeNat) (h : p∈orderedPrimes N) := hmin p.val p.property ((prime_mem N p).mp h)
  have hlo : ∀ p∈lo,5≤p.val := fun p h=>hp p (he ▸ List.mem_append_left [r] h)
  have hr : 5≤r.val := hp r (he ▸ List.mem_append_right lo (by simp))
  have h : ∃ ps : List PrimeNat, 1 < Fintype.card (Tuple ps) ∧
      Fintype.card (Tuple ps) < N ∧
      ∃ G : Tuple (orderedPrimes N)→Tuple ps,
        Harmonic _ G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y := by
    have hc : Fintype.card (Tuple (orderedPrimes N))=N :=
      (card_tuple _).trans (ordered_product N hsq)
    rw [he] at hc ⊢
    obtain ⟨m,hm,G,hG,hi⟩ := label_strict r lo hlo hr hord hlt
    exact ⟨lo++[m],tuple_card_last_gt_one lo m,hc ▸ hm,G,hG,hi⟩
  obtain ⟨ps,hm,hmn,G,hG,hi⟩ := h
  let g : Coordinates N→Tuple ps := fun x => G (packCoordinates x)
  have hinj (x y : Coordinates N) : g x=g y ↔ y=x ∨ y=(fun i=> -x i) :=
    reflect_coordinates G hi x y
  exact finiteUniform_odd_squarefree_coordinate (by omega) ho hsq g
    (fun x => (hinj _ _).mpr (Or.inr (by funext i; simp)))
    (harmonic_coordinates G hG) (fun x y h => (hinj x y).mp h) hm hmn

theorem finiteUniform_all_large_prime_excess (hn : 1 < N) (ho : Odd N)
    (hM : 5≤excess N) (hmin : ∀ p : ℕ,Nat.Prime p → p∣N → 5≤p) :
    residueLaw N := by
  have hr := radical_gt_one hn
  obtain ⟨G,hs,hi,hG⟩ := same_coordinate_label (N:=radical N) hr
    (fun p hp hd => hmin p hp (hd.trans (radical_dvd N)))
  exact finiteUniform_odd_radical_coordinate_lift hn ho hM G hs hi hG

theorem finiteUniform_all_large_primes (hn : 1 < N) (ho : Odd N)
    (hmin : ∀ p : ℕ,Nat.Prime p → p∣N → 5≤p) : residueLaw N := by
  by_cases hM : excess N=1
  · have hs := excess_mul_radical N
    rw [hM,one_mul] at hs
    exact finiteUniform_all_large_prime_squarefree hn ho (hs ▸ radical_squarefree N) hmin
  · have hp := Nat.minFac_prime hM
    have hd := Nat.minFac_dvd (excess N)
    have hdiv : excess N ∣ N := ⟨radical N,(excess_mul_radical N).symm⟩
    have h5 := hmin _ hp (hd.trans hdiv)
    have hpos : 0 < excess N := by
      have h := excess_mul_radical N
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,zero_mul] at h
      omega
    exact finiteUniform_all_large_prime_excess hn ho (h5.trans (Nat.le_of_dvd hpos hd)) hmin

#print axioms same_coordinate_label
#print axioms finiteUniform_all_large_prime_squarefree
#print axioms finiteUniform_all_large_prime_excess
#print axioms finiteUniform_all_large_primes
end CyclePilotPrimeList
