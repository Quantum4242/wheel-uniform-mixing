import CyclePilotTernaryRadical
import CyclePilotTernaryStrictTop
import CyclePilotSixthC15
import CyclePilotPrimePowerCharacterUAM

/-! Completion of the actual squarefree odd physical cycle family. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotPrimeList
open CyclePilotAxis CyclePilotTuple CyclePilotFullRootLabel CyclePilotRadical
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem odd_prime_ge_five_or_three (ho : Odd N) (p : PrimeNat) (hp : p.val∣N) :
    p.val=3 ∨ 5≤p.val := by
  have h := odd_prime_divisor_ge_three ho p hp
  by_cases h3 : p.val=3
  · exact Or.inl h3
  · right
    by_contra! he
    have h4 : p.val=4 := by omega
    have hp := p.property
    rw [h4] at hp
    exact (by decide : ¬Nat.Prime 4) hp

theorem finiteUniform_ternary_squarefree (hn : 1<N) (ho : Odd N)
    (hsq : Squarefree N) (h3 : 3∣N)
    (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p) : residueLaw N := by
  classical
  obtain ⟨lo,r,he,hlo,hr,hord,hlt⟩ := ordered_ternary_split ho h3 hother
  have hc : Fintype.card (Tuple (orderedPrimes N))=N :=
    (card_tuple _).trans (ordered_product N hsq)
  by_cases hr7 : 7≤r.val
  · have h : ∃ ps : List PrimeNat, 1<Fintype.card (Tuple ps) ∧
        Fintype.card (Tuple ps)<N ∧
        ∃ G : Tuple (orderedPrimes N)→Tuple ps,
          Harmonic _ G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y := by
      rw [he] at hc ⊢
      obtain ⟨m,hm,G,hG,hi⟩ := label_ternary_strict r lo hlo hr7 hord hlt
      exact ⟨three::(lo++[m]),tuple_card_last_gt_one (three::lo) m,hc ▸ hm,G,hG,hi⟩
    obtain ⟨ps,hm,hmn,G,hG,hi⟩ := h
    let g : Coordinates N→Tuple ps := fun x => G (packCoordinates x)
    have hinj (x y : Coordinates N) : g x=g y ↔ y=x ∨ y=(fun i=> -x i) :=
      reflect_coordinates G hi x y
    exact finiteUniform_odd_squarefree_coordinate (by omega) ho hsq g
      (fun x => (hinj _ _).mpr (Or.inr (by funext i; simp)))
      (harmonic_coordinates G hG) (fun x y h => (hinj x y).mp h) hm hmn
  · have hr5 : r.val=5 := by
      by_contra! h
      have h6 : r.val=6 := by omega
      have hp := r.property
      rw [h6] at hp
      exact (by decide : ¬Nat.Prime 6) hp
    have hlo0 : lo=[] := by
      cases lo with
      | nil => rfl
      | cons p ps =>
        have h := hlo p (List.mem_cons_self ..)
        have h' := hlt p (List.mem_cons_self ..)
        omega
    have hN := ordered_product N hsq
    rw [he,hlo0] at hN
    change 3*(r.val*1)=N at hN
    rw [hr5] at hN
    exact residueLaw_congr (by omega : 15=N) CyclePilotSixthCertificate.finiteUniform15

theorem finiteUniform_all_odd_squarefree (hn : 1<N) (ho : Odd N)
    (hsq : Squarefree N) : residueLaw N := by
  by_cases h3 : 3∣N
  · by_cases hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p
    · exact finiteUniform_ternary_squarefree hn ho hsq h3 hother
    · have hs : N.primeFactors={3} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hp
          have hpp := Nat.mem_primeFactors.mp hp
          rcases odd_prime_ge_five_or_three ho ⟨p,hpp.1⟩ hpp.2.1 with h|h
          · exact h
          · exact False.elim (hother ⟨p,hpp.1,hpp.2.1,h⟩)
        · intro he
          subst p
          exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne N)).mpr ⟨by decide,h3⟩
      have hN := Nat.prod_primeFactors_of_squarefree hsq
      rw [hs,Finset.prod_singleton] at hN
      have hC : residueLaw 3 := CyclePilotPrimePowerCharacterUAM.finiteUniform_primePower (h:=1) (k:=0) (by decide)
      exact residueLaw_congr hN hC
  · apply finiteUniform_all_large_prime_squarefree hn ho hsq
    intro p hp hd
    rcases odd_prime_ge_five_or_three ho ⟨p,hp⟩ hd with h|h
    · change p=3 at h
      exact False.elim (h3 (h ▸ hd))
    · exact h

#print axioms finiteUniform_ternary_squarefree
#print axioms finiteUniform_all_odd_squarefree
end CyclePilotPrimeList
