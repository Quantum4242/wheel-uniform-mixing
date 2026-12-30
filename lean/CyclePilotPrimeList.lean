import CyclePilotCanonicalRadicalLift
import CyclePilotTupleTop

/-! Canonical increasing list of the actual prime factors of N. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotPrimeList
open CyclePilotAxis CyclePilotTuple CyclePilotFullRootLabel
variable (N : ℕ) [NeZero N]

abbrev primeEmbed : PrimeAxis N ↪ PrimeNat :=
  ⟨fun p => ⟨p.val,primeAxis_prime p⟩,fun _ _ h => Subtype.ext (congrArg (fun p : PrimeNat => p.val) h)⟩

def primeSet : Finset PrimeNat := N.primeFactors.attach.map (primeEmbed N)

def orderedPrimes : List PrimeNat := (primeSet N).sort (· ≤ ·)

theorem prime_mem (p : PrimeNat) : p∈orderedPrimes N ↔ p.val ∣ N := by
  rw [orderedPrimes,Finset.mem_sort,primeSet,Finset.mem_map]
  constructor
  · rintro ⟨i,_,he⟩
    exact (congrArg Subtype.val he) ▸ primeAxis_dvd i
  · intro hd
    obtain ⟨i,hi⟩ := primeAxis_cover p.val p.property hd
    exact ⟨i,Finset.mem_attach _ _,Subtype.ext hi⟩

theorem ordered_nodup : (orderedPrimes N).Nodup :=
  Finset.sort_nodup _ _

theorem ordered_pairwise : (orderedPrimes N).Pairwise (fun p q => p.val < q.val) := by
  have h := Finset.pairwise_sort (primeSet N) (· ≤ ·)
  have hn := List.nodup_iff_pairwise_ne.mp (ordered_nodup N)
  exact (List.pairwise_and_iff.mpr ⟨h,hn⟩).imp (fun he =>
    lt_of_le_of_ne he.1 (fun heq => he.2 (Subtype.ext heq)))

theorem ordered_nonempty (hn : 1 < N) : orderedPrimes N ≠ [] := by
  intro he
  have hs : primeSet N = ∅ := by
    rw [← Finset.sort_toFinset (primeSet N) (· ≤ ·)]
    exact congrArg List.toFinset he
  have hN : N.primeFactors = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hm : primeEmbed N ⟨p,hp⟩ ∈ primeSet N :=
      Finset.mem_map.mpr ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩
    rw [hs] at hm
    exact Finset.notMem_empty _ hm
  rcases Nat.primeFactors_eq_empty.mp hN with h|h <;> omega

theorem ordered_split (hn : 1 < N) :
    ∃ (lo : List PrimeNat) (r : PrimeNat),
      orderedPrimes N = lo++[r] ∧ lo.Pairwise (fun p q=>p.val < q.val) ∧
      ∀ p∈lo,p.val < r.val := by
  rcases List.eq_nil_or_concat' (orderedPrimes N) with h|⟨lo,r,he⟩
  · exact False.elim (ordered_nonempty N hn h)
  · have hp := ordered_pairwise N
    rw [he,List.pairwise_append] at hp
    exact ⟨lo,r,he,hp.1,fun p h => hp.2.2 p h r (by simp)⟩

theorem ordered_product (hsq : Squarefree N) :
    ((orderedPrimes N).map Subtype.val).prod = N := by
  calc
    _ = ∏ p ∈ (orderedPrimes N).toFinset, p.val := by
      symm
      exact List.prod_toFinset _ (ordered_nodup N)
    _ = ∏ p ∈ primeSet N,p.val := by rw [orderedPrimes,Finset.sort_toFinset]
    _ = ∏ i ∈ N.primeFactors.attach, i.val := Finset.prod_map _ _ _
    _ = ∏ p ∈ N.primeFactors,p := Finset.prod_attach N.primeFactors (fun x : ℕ => x)
    _ = N := Nat.prod_primeFactors_of_squarefree hsq

#print axioms prime_mem
#print axioms ordered_pairwise
#print axioms ordered_split
#print axioms ordered_product
end CyclePilotPrimeList
