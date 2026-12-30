import CyclePilotFullRootHarmonic

/-! Descending decoder by a largest differing coordinate. This is an
actual full-root bijection, not merely a symmetric real-spectrum label. -/

open scoped BigOperators
namespace CyclePilotFullRootLabel
open Finset CyclePilotAxis CyclePilotResidueBlock
variable {N : ℕ} [NeZero N]

theorem H_flags (ho : Odd N) {x y : Coordinates N} (h : H x=H y) (i : PrimeAxis N) :
    x i=0 ↔ y i=0 := by
  rw [← H_zero_iff ho x i,← H_zero_iff ho y i,congrFun h i]

/-- The highest differing coordinate is impossible: its upper axes
already agree and the lower scales depend only on the preserved flags. -/
theorem H_injective (ho : Odd N) : Function.Injective (H (N:=N)) := by
  classical
  intro x y hxy
  by_contra hn
  let D := (Finset.univ : Finset (PrimeAxis N)).filter (fun i => x i≠y i)
  have hex : ∃ i, x i≠y i := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨j,hj⟩ := hex
  have hne : D.Nonempty := ⟨j,by simp [D,hj]⟩
  let i := D.max' hne
  have hi : i∈D := Finset.max'_mem _ _
  have hdiff : x i≠y i := (Finset.mem_filter.mp hi).2
  have hupper (k : PrimeAxis N) (hk : i.val < k.val) : x k=y k := by
    by_contra h
    have hm : k∈D := by simp [D,h]
    have hle : k ≤ i := Finset.le_max' _ _ hm
    exact (not_le_of_gt hk) hle
  have hscale : scale x i=scale y i := by
    unfold scale
    apply prod_congr rfl
    intro k hk
    have hki : k≠i := Finset.ne_of_mem_erase hk
    by_cases hl : k.val < i.val
    · have hflag := H_flags ho hxy k
      simp only [crossScale,ite_eq_left hl,lowerScale,hflag]
    · have hval : k.val≠i.val := fun h => hki (Subtype.ext h)
      have hgt : i.val < k.val := by omega
      rw [hupper k hgt]
  letI : Fact (Nat.Prime i.val) := ⟨primeAxis_prime i⟩
  have hh := congrFun hxy i
  change x i * scale x i = y i * scale y i at hh
  rw [hscale] at hh
  exact hdiff (mul_right_cancel₀ (scale_ne_zero ho y i) hh)

theorem H_bijective (ho : Odd N) : Function.Bijective (H (N:=N)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨H_injective ho,rfl⟩

theorem coordinates_card (hsq : Squarefree N) :
    Fintype.card (Coordinates N)=N := by
  unfold Coordinates
  rw [Fintype.card_pi]
  simp_rw [ZMod.card]
  change (∏ x ∈ N.primeFactors.attach, x.val)=N
  exact (Finset.prod_attach N.primeFactors (fun x : ℕ => x)).trans (Nat.prod_primeFactors_of_squarefree hsq)

def actualH (j : ZMod N) : Coordinates N := H (primeCoordinates j)

theorem actualH_injective (ho : Odd N) (hsq : Squarefree N) :
    Function.Injective (actualH (N:=N)) :=
  (H_injective ho).comp (axisPoint_injective_squarefree primeAxis_dvd hsq primeAxis_cover)

theorem actualH_bijective (ho : Odd N) (hsq : Squarefree N) :
    Function.Bijective (actualH (N:=N)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨actualH_injective ho hsq,
    by rw [ZMod.card,coordinates_card hsq]⟩

theorem actualH_fibre_zero (ho : Odd N) (hsq : Squarefree N)
    (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
    ∑ l : Fin p, actualH (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
  subst p
  exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
    (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i))
    H (H_fibre_zero ho) i a

/-- Root label H is a genuine bijection into the canonical group of
cardinality N, and is harmonic on every prime fibre of the actual root. -/
theorem full_root_label_exists (ho : Odd N) (hsq : Squarefree N) :
    ∃ H' : ZMod N→Coordinates N, Function.Bijective H' ∧
      (∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
        ∑ l : Fin p, H' (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) ∧
      Fintype.card (Coordinates N)=N :=
  ⟨actualH,actualH_bijective ho hsq,actualH_fibre_zero ho hsq,coordinates_card hsq⟩

#print axioms H_flags
#print axioms H_injective
#print axioms H_bijective
#print axioms coordinates_card
#print axioms actualH_injective
#print axioms actualH_bijective
#print axioms actualH_fibre_zero
#print axioms full_root_label_exists
end CyclePilotFullRootLabel

