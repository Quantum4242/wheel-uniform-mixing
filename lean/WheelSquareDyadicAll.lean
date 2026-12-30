import WheelSquareDyadicPrimePower
import WheelSquareDyadicPure
import WheelSquareDyadicMixedAll

noncomputable section
namespace WheelSquareDyadicAll
open scoped BigOperators
open WheelOddFamilies CyclePilotRadical WheelSquareDyadicData

/-- All rim orders divisible by eight with large square total order. The
three arithmetic core types (one, prime power, mixed) exhaust this class. -/
theorem factored (a m:ℕ) [NeZero m] (ho:Odd m) (hns:Case (8*2^a*m)) (B0:ℝ) (hB0:0≤B0) : lateLaw (8*2^a*m) B0 := by
  by_cases hm:m=1
  · subst m
    have ha:0<a := by
      by_contra! h
      have ha:a=0 := by omega
      subst a
      obtain ⟨s,l,he,hl,hq,hN⟩:=hns
      norm_num at hN
    have hb:2≤2^a := Nat.le_self_pow (by omega) _
    have hp (p:ℕ) (hp:p.Prime) (hd:p∣8*2^a) : p=2 := by
      rw [show 8*2^a=2^(a+3) by rw [pow_add]; norm_num; ring] at hd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    simpa only [mul_one] using WheelSquareDyadicPure.pure_core (b:=2^a) hb hp (by simpa only [mul_one] using hns) B0 hB0
  have hm1:1<m := by have := NeZero.ne m; omega
  by_cases hp:Nat.Prime (radical m)
  · have hpow : m=(radical m)^m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hq hd=>
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (radical_prime_cover (NeZero.ne m) hq hd))
    obtain ⟨h,he⟩ := radical_odd ho
    rw [he] at hpow hp
    cases hk:m.primeFactorsList.length with
    | zero=>rw [hk,pow_zero] at hpow; omega
    | succ k=>
      rw [hk,pow_succ] at hpow
      have e : 8*2^a*((2*h+1)^k*(2*h+1))=8*2^a*m := by rw [←hpow]
      exact (lateLaw_congr e B0).mp (WheelSquareDyadicPrimePower.prime_power (a:=a) (k:=k) hp (by rwa [e]) B0 hB0)
  · exact WheelSquareDyadicMixedAll.mixed a m hm1 ho hp hns B0 hB0

theorem all_square {n:ℕ} [NeZero n] (hd:8∣n) (hns:Case n) (B0:ℝ) (hB0:0≤B0) : lateLaw n B0 := by
  obtain ⟨d,rfl⟩ := hd
  have hd0:d≠0 := by intro h; exact NeZero.ne (8*d) (by simp [h])
  obtain ⟨a,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hd0
  letI : NeZero m := ⟨by obtain ⟨k,hk⟩:=ho; omega⟩
  have e:8*2^a*m=8*d := by rw [he]; ring
  exact (lateLaw_congr e B0).mp (factored a m ho (by rwa [e]) B0 hB0)

#print axioms all_square
end WheelSquareDyadicAll
