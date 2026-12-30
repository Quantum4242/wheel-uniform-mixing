import CyclePilotRatioCombine
import CyclePilotCoordinateTuple
import CyclePilotPrimeIntroCRT

/-! Actual squarefree odd ratio masks lifted from ordered prime tuples. -/
noncomputable section
namespace CyclePilotRatioSquarefree
open Finset CyclePilotRatioCombine CyclePilotTuple CyclePilotAxis CyclePilotPrimeList CyclePilotFullRootLabel
variable {N : ℕ} [NeZero N] {F : Type*} [Field F]

private theorem odd_prime_ge_three (ho : Odd N) (p : PrimeNat) (hp : p.val∣N) : 3≤p.val := by
  have h2 := p.property.two_le
  by_contra! h
  have he : p.val=2 := by omega
  have hd : 2∣N := he ▸ hp
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)

private theorem prime_ge_five_or_three (ho : Odd N) (p : PrimeNat) (hp : p.val∣N) : p.val=3 ∨ 5≤p.val := by
  have h := odd_prime_ge_three ho p hp
  by_cases h3 : p.val=3
  · exact Or.inl h3
  · right
    by_contra! he
    have h4 : p.val=4 := by omega
    have hp := p.property
    rw [h4] at hp
    exact (by decide : ¬Nat.Prime 4) hp

theorem tuple_ratio (ho : Odd N) (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ A : Tuple (orderedPrimes N)→F, CyclePilotTuple.Harmonic _ A ∧ (∀ x,A x≠0) ∧
      ∀ x,x≠CyclePilotTuple.zero _ → A (CyclePilotTuple.neg _ x)=r*A x ∨ A (CyclePilotTuple.neg _ x)=r⁻¹*A x := by
  classical
  by_cases h3 : 3∣N
  · let three : PrimeNat := ⟨3,Nat.prime_three⟩
    have hmem : three∈orderedPrimes N := (prime_mem N _).mpr h3
    have hord := ordered_pairwise N
    cases he : orderedPrimes N with
    | nil => rw [he] at hmem; simp at hmem
    | cons p ps =>
      rw [he] at hmem hord
      have hp : p.val∣N := (prime_mem N _).mp (he ▸ List.mem_cons_self ..)
      have hpg := odd_prime_ge_three ho p hp
      have hhead : p=three := by
        rcases List.mem_cons.mp hmem with h|h
        · exact h.symm
        · have ht := (List.pairwise_cons.mp hord).1 three h
          change p.val<3 at ht
          omega
      subst p
      have htail : ∀ q∈ps,5≤q.val := by
        intro q h
        have hlt := (List.pairwise_cons.mp hord).1 q h
        change 3<q.val at hlt
        by_contra! hh
        have h4 : q.val=4 := by omega
        have hprime := q.property
        rw [h4] at hprime
        exact (by decide : ¬Nat.Prime 4) hprime
      exact ratio_ternary ps htail r hr0 hr1 hrn
  · have hp : ∀ p∈orderedPrimes N,5≤p.val := by
      intro p hp
      have hd := (prime_mem N p).mp hp
      rcases prime_ge_five_or_three ho p hd with he|he
      · exact False.elim (h3 (he ▸ hd))
      · exact he
    obtain ⟨A,_,hA,hAn,hAr⟩ := ratio_full (orderedPrimes N) hp r hr0 hr1 hrn
    exact ⟨A,hA,hAn,hAr⟩

theorem squarefree_ratio_mask (ho : Odd N) (hsq : Squarefree N)
    (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ A : ZMod N→F, CyclePilotPrimeIntroCRT.Harmonic A ∧ (∀ x,A x≠0) ∧
      ∀ x,x≠0 → A (-x)=r*A x ∨ A (-x)=r⁻¹*A x := by
  classical
  obtain ⟨C,hC,hCn,hCr⟩ := tuple_ratio (N:=N) ho r hr0 hr1 hrn
  let t (x : ZMod N) := packCoordinates (primeCoordinates x)
  let A (x : ZMod N) := C (t x)
  have hneg (x : ZMod N) : t (-x)=CyclePilotTuple.neg _ (t x) := by
    dsimp [t,primeCoordinates]
    rw [axisPoint_neg,pack_coordinate_neg]
  have hzero : t 0=CyclePilotTuple.zero _ := by
    have hcoord : primeCoordinates (0:ZMod N)=0 := by
      funext i
      change ZMod.castHom (primeAxis_dvd i) (ZMod i.val) 0=0
      exact map_zero _
    dsimp [t]
    rw [hcoord]
    apply (coordinateEquiv (N:=N)).symm.injective
    change unpackCoordinates (packCoordinates (0:Coordinates N))=unpackCoordinates (CyclePilotTuple.zero _)
    rw [unpack_pack_coordinates]
    have hz (ps : List PrimeNat) : CyclePilotTuple.zero ps=(0:Tuple ps) := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        change (0,CyclePilotTuple.zero ps)=(0,0)
        rw [ih]
    rw [hz]
    change 0 = unpackCoordinateHom (N:=N) 0
    exact (unpackCoordinateHom (N:=N)).map_zero.symm
  have hinj : Function.Injective t := (coordinateEquiv (N:=N)).injective.comp
    (axisPoint_injective_squarefree primeAxis_dvd hsq primeAxis_cover)
  refine ⟨A,?_,fun x=>hCn _,?_⟩
  · intro p hp hd j
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i))
      (fun x=>C (packCoordinates x)) (harmonic_coordinates C hC) i j
  · intro x hx
    change C (t (-x))=r*C (t x) ∨ C (t (-x))=r⁻¹*C (t x)
    rw [hneg]
    exact hCr _ (fun he=>hx (hinj (he.trans hzero.symm)))

#print axioms tuple_ratio
#print axioms squarefree_ratio_mask
end CyclePilotRatioSquarefree
