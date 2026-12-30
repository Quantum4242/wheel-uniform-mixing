import WheelDyadicPrimePackExists
import WheelDyadicMixedAllExists

noncomputable section
namespace WheelDyadicAllPackExists
open WheelDyadicPackExists WheelDyadicPackSources CyclePilotRadical WheelDyadicMixedAllExists
set_option maxHeartbeats 1200000

/-- Full arithmetic factorization of the spectral pack, independent
of the clock size. Its cardinal is exactly the one used by the rational
small-square certificates. -/
theorem factored (a m:ℕ) [NeZero m] (ho:Odd m) :
    Nonempty (Packed (8*2^a*m) (cardSize a m)) := by
  by_cases hm:m=1
  · subst m
    have hb:0<2^a := by positivity
    have hp (p:ℕ) (hp:p.Prime) (hd:p∣8*2^a) : p=2 := by
      rw [show 8*2^a=2^(a+3) by rw [pow_add]; norm_num; ring] at hd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    simpa [cardSize] using (pure_core (b:=2^a) hb hp)
  have hm1:1<m := by have := NeZero.ne m; omega
  by_cases hp:Nat.Prime (radical m)
  · have hpow:m=(radical m)^m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hq hd=>
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (radical_prime_cover (NeZero.ne m) hq hd))
    obtain ⟨h,he⟩ := radical_odd ho
    rw [he] at hpow hp
    cases hk:m.primeFactorsList.length with
    | zero=>rw [hk,pow_zero] at hpow; omega
    | succ k=>
      rw [hk,pow_succ] at hpow
      exact packed_congr (congrArg (fun x:ℕ=>8*2^a*x) hpow.symm)
        (congrArg (cardSize a) hpow.symm)
        (WheelDyadicPrimePackExists.prime_power (a:=a) (k:=k) hp)
  · exact WheelDyadicMixedAllExists.mixed a m hm1 ho hp

#print axioms factored
end WheelDyadicAllPackExists
