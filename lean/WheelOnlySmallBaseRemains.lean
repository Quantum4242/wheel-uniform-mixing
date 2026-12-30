import WheelPuncturedPrefixTables
import WheelPuncturedOrdinary9
import WheelAllSquareEven
import WheelAllOddFull
import WheelAllFourfoldOdd
import WheelTwiceOddAllPrimePower
import WheelDyadicNonsquare
import WheelObstruction

noncomputable section
namespace WheelOnlySmallBaseRemains
open WheelOddFamilies WheelPuncturedAllRouting WheelPuncturedLargePrime CyclePilotRadical

theorem mixed (HB:BasePunctured) {m:ℕ} [NeZero m] [NeZero (2*m)]
    (hm:3≤m) (ho:Odd m) (hmix:¬Nat.Prime (radical m)) (B:ℝ) (hB:0≤B) :
    lateLaw (2*m) B :=
  (allMixed WheelPuncturedOrdinary9.ordinary9 WheelPuncturedPrefixTables.prefix5 HB ho hm hmix).physical hm ho B hB

/-- All arithmetic cases are now closed modulo the finitely many
punctured core seed laws in BasePunctured. -/
theorem all_positive (HB:BasePunctured) {n:ℕ} [NeZero n]
    (hn:3≤n) (hne:n≠4) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases ho:Odd n
  · exact WheelAllOddFull.all_odd hn ho B hB
  have h2:2∣n:=even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
  by_cases h8:8∣n
  · by_cases hs:IsSquare (n+1)
    · obtain ⟨s,hs⟩:=hs
      have hs':n+1=s^2 := by simpa [pow_two] using hs
      have hso:Odd s := by
        rw [Nat.odd_iff]
        have hsq:(s*s)%2=1 := by rw [←pow_two,←hs']; omega
        rw [Nat.mul_mod] at hsq
        have hlt:s%2<2 := Nat.mod_lt _ (by decide)
        interval_cases (s%2) <;> norm_num at *
      exact WheelAllSquareEven.all n s hn hs' hso B hB
    · exact WheelDyadicNonsquare.all_nonsquare h8 hs B hB
  by_cases h4:4∣n
  · obtain ⟨m,rfl⟩:=h4
    have hm:0<m := by omega
    letI : NeZero m := ⟨hm.ne'⟩
    have hmo:Odd m := by
      rw [Nat.odd_iff]
      by_contra! h
      have hd:2∣m:=Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨k,hk⟩:=hd
      apply h8; exact ⟨k,by rw [hk]; ring⟩
    have hm3:3≤m := by obtain ⟨k,hk⟩:=hmo; omega
    exact WheelAllFourfoldOdd.all_fourfold hm3 hmo B hB
  · obtain ⟨m,rfl⟩:=h2
    have hm:0<m := by omega
    letI : NeZero m := ⟨hm.ne'⟩
    have hmo:Odd m := by
      rw [Nat.odd_iff]
      by_contra! h
      obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega: m%2=0)
      apply h4; exact ⟨k,by rw [hk]; ring⟩
    have hm3:3≤m := by obtain ⟨k,hk⟩:=hmo; omega
    by_cases hp:Nat.Prime (radical m)
    · have hpow:m=(radical m)^m.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hq hd=>
          (Nat.prime_dvd_prime_iff_eq hq hp).mp (radical_prime_cover (NeZero.ne m) hq hd))
      let k:=m.primeFactorsList.length
      have hk:0<k := by
        by_contra! h
        have he:k=0:=by omega
        change m=(radical m)^k at hpow
        rw [he,pow_zero] at hpow
        omega
      change m=(radical m)^k at hpow
      letI : NeZero (2*(radical m)^k) := ⟨by rw [←hpow]; exact NeZero.ne (2*m)⟩
      exact (lateLaw_congr (congrArg (fun x:ℕ=>2*x) hpow) B).mpr
        (WheelTwiceOddAllPrimePower.all (radical m) k hp (radical_odd hmo) hk B hB)
    · exact mixed HB hm3 hmo hp B hB

#print axioms all_positive
end WheelOnlySmallBaseRemains
