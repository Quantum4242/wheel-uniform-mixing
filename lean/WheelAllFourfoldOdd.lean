import WheelFourfoldPrimePower
import WheelFourfoldAllMixed

noncomputable section
namespace WheelAllFourfoldOdd
open scoped BigOperators
open WheelOddFamilies CyclePilotRadical CyclePilotPrimeList WheelFourfoldPrimePower

/-- Every wheel with rim n=4*m, m odd and m≥3, has exact UAM with
arbitrarily late positive sampling times and at most n/2+1 atoms.
Includes every prime power and every mixed odd core. The excluded m=1
is precisely the W4 obstruction. -/
theorem all_fourfold {m:ℕ} [NeZero m] [NeZero (4*m)] (hm:3≤m) (ho:Odd m) (B0:ℝ) (hB0:0≤B0) : lateLaw (4*m) B0 := by
  by_cases hp:Nat.Prime (radical m)
  · have hpow : m=(radical m)^m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hq hd=>
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (radical_prime_cover (NeZero.ne m) hq hd))
    let k := m.primeFactorsList.length
    have hk:0<k := by
      by_contra! hh
      have hk0:k=0 := by omega
      change m=(radical m)^k at hpow
      rw [hk0,pow_zero] at hpow
      omega
    change m=(radical m)^k at hpow
    letI : NeZero (4*(radical m)^k) := ⟨by rw [← hpow]; exact NeZero.ne (4*m)⟩
    exact (lateLaw_congr (congrArg (fun r:ℕ=>4*r) hpow.symm) B0).mp
      (all_prime_power (radical m) k hp (radical_odd ho) hk B0 hB0)
  · exact wheel_fourfold_mixed_radical (by omega) ho hp B0 hB0

#print axioms all_fourfold
end WheelAllFourfoldOdd
