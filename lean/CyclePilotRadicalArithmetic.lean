import CyclePilotFullRootDecode
import CyclePilotCanonicalPowerAxis

/-! Canonical squarefree radical and excess multiplier of any odd order.
The direct residue lift now receives its factorization and full-root
label automatically; only the central symmetric harmonic G is supplied. -/

open scoped BigOperators
namespace CyclePilotRadical
open Finset CyclePilotAxis CyclePilotFullRootLabel CyclePilotResidueBlock

def radical (n : ℕ) : ℕ := ∏ p∈n.primeFactors,p
def excess (n : ℕ) : ℕ := n/radical n

theorem radical_squarefree (n : ℕ) : Squarefree (radical n) :=
  Nat.squarefree_prod_primeFactors n

theorem radical_dvd (n : ℕ) : radical n∣n := Nat.prod_primeFactors_dvd n

theorem excess_mul_radical (n : ℕ) : excess n*radical n=n :=
  Nat.div_mul_cancel (radical_dvd n)

theorem radical_prime_cover {n p : ℕ} (hn : n≠0) (hp : Nat.Prime p) (hd : p∣n) :
    p∣radical n := by
  have hm : p∈n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp,hd⟩
  have hm' : p∈(radical n).primeFactors := by
    simpa only [radical,Nat.primeFactors_prod_primeFactors] using hm
  exact (Nat.mem_primeFactors.mp hm').2.1

theorem radical_gt_one {n : ℕ} (hn : 1<n) : 1<radical n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (radical_squarefree n).ne_zero.bot_lt
    (radical_prime_cover (by omega) hp hd))

theorem odd_of_dvd_odd {a b : ℕ} (hd : a∣b) (ho : Odd b) : Odd a := by
  apply Nat.not_even_iff_odd.mp
  intro he
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hd))

theorem radical_odd {n : ℕ} (ho : Odd n) : Odd (radical n) :=
  odd_of_dvd_odd (radical_dvd n) ho

theorem excess_odd {n : ℕ} (ho : Odd n) : Odd (excess n) :=
  odd_of_dvd_odd (Nat.div_dvd_of_dvd (radical_dvd n)) ho

instance radical_neZero (n : ℕ) : NeZero (radical n) :=
  ⟨(radical_squarefree n).ne_zero⟩

#print axioms radical_squarefree
#print axioms excess_mul_radical
#print axioms radical_prime_cover
#print axioms radical_gt_one
#print axioms radical_odd
#print axioms excess_odd
end CyclePilotRadical

