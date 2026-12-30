import CyclePilotPowerAxisCertificate
import Mathlib.Data.Nat.Factorization.Basic

/-! Canonical mixed prime-power axes from the actual factorization of N.
No supplied factor choices remain in the final certificate. -/
open scoped BigOperators
namespace CyclePilotAxis
variable {N : ℕ} [NeZero N]

def primePowerLower (i : PrimeAxis N) : ℕ :=
  i.val ^ (N.factorization i.val - 1)

theorem primePowerAxis_eq (i : PrimeAxis N) :
    primePowerLower i * i.val = i.val ^ N.factorization i.val := by
  have hp := (primeAxis_prime i).factorization_pos_of_dvd (NeZero.ne N) (primeAxis_dvd i)
  unfold primePowerLower
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N.factorization i.val)]

instance primePowerAxis_neZero (i : PrimeAxis N) :
    NeZero (primePowerLower i*i.val) :=
  ⟨by rw [primePowerAxis_eq]; exact pow_ne_zero _ (primeAxis_prime i).ne_zero⟩

theorem primePowerAxis_dvd (i : PrimeAxis N) : primePowerLower i*i.val ∣ N := by
  rw [primePowerAxis_eq]
  exact Nat.ordProj_dvd N i.val

theorem primePowerAxis_cofactor_unit (i : PrimeAxis N) :
    ¬ i.val ∣ N/(primePowerLower i*i.val) := by
  rw [primePowerAxis_eq]
  exact Nat.not_dvd_ordCompl (primeAxis_prime i) (NeZero.ne N)

theorem primePowerAxis_other_divides (i k : PrimeAxis N) (hk : k≠i) :
    primePowerLower k*k.val ∣ N/i.val := by
  have hcp : k.val.Coprime i.val :=
    (Nat.coprime_primes (primeAxis_prime k) (primeAxis_prime i)).mpr (fun h => hk (Subtype.ext h))
  have hc : (primePowerLower k*k.val).Coprime i.val := by
    rw [primePowerAxis_eq]
    simpa using Nat.Coprime.pow (N.factorization k.val) 1 hcp
  have hd : primePowerLower k*k.val ∣ (N/i.val)*i.val := by
    rw [Nat.div_mul_cancel (primeAxis_dvd i)]
    exact primePowerAxis_dvd k
  exact hc.dvd_mul_right.mp hd

noncomputable def primePowerModuli (N : ℕ) : List ℕ :=
  N.primeFactors.toList.map (fun p => p ^ N.factorization p)

theorem primePowerModuli_prod (N : ℕ) [NeZero N] :
    (primePowerModuli N).prod=N := by
  unfold primePowerModuli
  rw [Finset.prod_map_toList]
  exact (Nat.prod_primeFactors_pow_factorization (NeZero.ne N)).symm

theorem primePowerModuli_pairwise (N : ℕ) :
    (primePowerModuli N).Pairwise Nat.Coprime := by
  unfold primePowerModuli
  rw [List.pairwise_map]
  have h := prime_list_pairwise N.primeFactors.toList N.primeFactors.nodup_toList
    (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hq))
  exact h.imp (fun {_ _} hc => Nat.Coprime.pow _ _ hc)

theorem primePowerModuli_cover (m : ℕ) (hm : m∈primePowerModuli N) :
    ∃ i : PrimeAxis N, primePowerLower i*i.val=m := by
  obtain ⟨p,hp,hr⟩ := List.mem_map.mp hm
  let i : PrimeAxis N := ⟨p,Finset.mem_toList.mp hp⟩
  exact ⟨i,(primePowerAxis_eq i).trans hr⟩

/-- Actual prime-power residue coordinates of a cyclic index. -/
def primePowerCoordinates (j : ZMod N) : ∀ i : PrimeAxis N, ZMod (primePowerLower i*i.val) :=
  axisPoint (p:=fun i=> primePowerLower i*i.val) primePowerAxis_dvd j

theorem primePowerCoordinate_card (N : ℕ) [NeZero N] :
    Fintype.card (∀ i : PrimeAxis N, ZMod (primePowerLower i*i.val)) = N := by
  rw [Fintype.card_pi]
  simp_rw [ZMod.card, primePowerAxis_eq]
  exact (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne N)).symm

theorem primePowerCoordinates_bijective : Function.Bijective (primePowerCoordinates (N:=N)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨power_axisPoint_injective primePowerAxis_dvd (primePowerModuli N)
    (primePowerModuli_prod N) (primePowerModuli_pairwise N) primePowerModuli_cover, ?_⟩
  rw [ZMod.card, primePowerCoordinate_card]

/-- The canonical all-odd-order label certificate.  Construct only a
symmetric, reflection-injective harmonic label on the actual prime-power
coordinate product, with zero sums in each prime top digit. The remaining
arithmetic indexing and spectral-relation proofs are automatic. -/
theorem odd_prime_power_axis_certificate {A : Type*} [AddCommGroup A]
    (hN : 1<N) (ho : Odd N)
    (g : (∀ i : PrimeAxis N, ZMod (primePowerLower i*i.val)) → A)
    (hs : ∀ x, g (fun i=> -x i)=g x)
    (hg : ∀ x i, ∑ l : Fin i.val,
      g (Function.update x i (x i+(l:ℕ) • (primePowerLower i:ZMod (primePowerLower i*i.val))))=0)
    (hinj : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i)) :
    (∀ v : ZMod N → ℤ, (∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j)=0 →
      CyclePilotProjection.pair v (fun j => g (primePowerCoordinates j))=0) ∧
    (∀ x y : ZMod N, g (primePowerCoordinates x)=g (primePowerCoordinates y) →
      y=x ∨ y= -x) :=
  odd_power_axis_certificate hN ho primePowerAxis_dvd primeAxis_prime
    primePowerAxis_other_divides primePowerAxis_cofactor_unit primeAxis_cover
    (primePowerModuli N) (primePowerModuli_prod N) (primePowerModuli_pairwise N)
    primePowerModuli_cover g hs hg hinj

#print axioms primePowerAxis_eq
#print axioms primePowerAxis_dvd
#print axioms primePowerAxis_cofactor_unit
#print axioms primePowerAxis_other_divides
#print axioms primePowerModuli_prod
#print axioms primePowerModuli_pairwise
#print axioms primePowerModuli_cover
#print axioms primePowerCoordinate_card
#print axioms primePowerCoordinates_bijective
#print axioms odd_prime_power_axis_certificate

end CyclePilotAxis

