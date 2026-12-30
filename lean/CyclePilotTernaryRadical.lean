import CyclePilotAllLargeOdd
import CyclePilotTernaryTupleSame

/-! The ternary same-size label gives every mixed odd exponent order
containing 3 and another prime, provided excess >= 5. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotPrimeList
open CyclePilotAxis CyclePilotTuple CyclePilotFullRootLabel CyclePilotRadical
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem odd_prime_divisor_ge_three (ho : Odd N) (p : PrimeNat) (hp : p.val∣N) :
    3≤p.val := by
  have h2 := p.property.two_le
  by_contra! h
  have he : p.val=2 := by omega
  rw [he] at hp
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := ho
  omega

theorem ordered_ternary_split (ho : Odd N) (h3 : 3∣N)
    (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p) :
    ∃ (lo : List PrimeNat) (r : PrimeNat),
      orderedPrimes N=three::(lo++[r]) ∧
      (∀ p∈lo,5≤p.val) ∧ 5≤r.val ∧
      lo.Pairwise (fun p q=>p.val < q.val) ∧ ∀ p∈lo,p.val < r.val := by
  have hmem : three∈orderedPrimes N := (prime_mem N _).mpr h3
  obtain ⟨q,hqp,hqd,hq5⟩ := hother
  have hqm : (⟨q,hqp⟩ : PrimeNat) ∈ orderedPrimes N := (prime_mem N _).mpr hqd
  have hord := ordered_pairwise N
  cases he : orderedPrimes N with
  | nil => rw [he] at hmem; simp at hmem
  | cons p ps =>
    rw [he] at hmem hqm hord
    have hp : p.val∣N := (prime_mem N _).mp (he ▸ List.mem_cons_self ..)
    have hpg := odd_prime_divisor_ge_three ho p hp
    have hhead : p=three := by
      rcases List.mem_cons.mp hmem with h|h
      · exact h.symm
      · have ht := (List.pairwise_cons.mp hord).1 three h
        change p.val<3 at ht
        omega
    subst p
    have htail : ∀ p∈ps,5≤p.val := by
      intro p h
      have hlt := (List.pairwise_cons.mp hord).1 p h
      change 3<p.val at hlt
      by_contra! he
      have h4 : p.val=4 := by omega
      have hp := p.property
      rw [h4] at hp
      exact (by decide : ¬Nat.Prime 4) hp
    rcases List.eq_nil_or_concat' ps with h|⟨lo,r,hs⟩
    · rw [h] at hqm
      simp only [List.mem_singleton] at hqm
      have hv : q=3 := congrArg Subtype.val hqm
      omega
    · have hord' := (List.pairwise_cons.mp hord).2
      rw [hs,List.pairwise_append] at hord'
      refine ⟨lo,r,congrArg (List.cons three) hs,?_,?_,hord'.1,?_⟩
      · intro p hp
        exact htail p (hs ▸ List.mem_append_left [r] hp)
      · exact htail r (hs ▸ List.mem_append_right lo (by simp))
      · intro p hp
        exact hord'.2.2 p hp r (by simp)

theorem same_ternary_coordinate_label (ho : Odd N) (h3 : 3∣N)
    (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p) :
    ∃ G : Coordinates N→Coordinates N,
      (∀x,G (fun i=> -x i)=G x) ∧
      (∀ x y,G x=G y → y=x ∨ y=(fun i=> -x i)) ∧
      ∀ x i,∑ a : ZMod i.val,G (Function.update x i a)=0 := by
  obtain ⟨lo,r,he,hlo,hr,hord,hlt⟩ := ordered_ternary_split ho h3 hother
  have h : ∃ G : Tuple (orderedPrimes N)→Tuple (orderedPrimes N),
      Harmonic _ G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y := by
    rw [he]
    exact label_ternary_same r lo hlo hr hord hlt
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
    rw [← map_sum,harmonic_coordinates U hU,map_zero]

theorem finiteUniform_ternary_mixed_excess (hn : 1 < N) (ho : Odd N)
    (h3 : 3∣N) (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p)
    (hM : 5≤excess N) : residueLaw N := by
  obtain ⟨p,hp,hpd,hp5⟩ := hother
  have h3r := radical_prime_cover (NeZero.ne N) (by decide : Nat.Prime 3) h3
  have hpr := radical_prime_cover (NeZero.ne N) hp hpd
  obtain ⟨G,hs,hi,hG⟩ := same_ternary_coordinate_label (N:=radical N)
    (radical_odd ho) h3r ⟨p,hp,hpr,hp5⟩
  exact finiteUniform_odd_radical_coordinate_lift hn ho hM G hs hi hG

#print axioms ordered_ternary_split
#print axioms same_ternary_coordinate_label
#print axioms finiteUniform_ternary_mixed_excess
end CyclePilotPrimeList
