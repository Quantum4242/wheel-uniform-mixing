import CyclePilotFourfoldAllMixed
import CyclePilotC4Boundary
import CyclePilotSixthC12
import CyclePilotSixthC20

/-! End-to-end exact random-time UAM for all single fourfold odd parts.
Includes the exceptional instantaneous boundary C4. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotPrimeList
open CyclePilotRadical CyclePilotFourfoldSectorUAM CyclePilotFourfoldPrimeUAM

theorem finiteUniform_C4 : residueLaw 4 := by
  let t := Real.pi/4
  have ht : 0<t := by dsimp [t]; positivity
  have hcos : (Real.cos t)^2=1/2 := by
    dsimp [t]
    rw [Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
  have hu := (CyclePilotC4Boundary.instantaneous_uniform_iff t).mpr hcos
  refine ⟨[t],fun _=>1,by simp,?_,by simp,by simp,?_⟩
  · intro x hx
    simpa only [List.mem_singleton.mp hx] using ht
  · intro i j
    simpa using hu i j

theorem finiteUniform_all_fourfold {m : ℕ} [NeZero m] [NeZero (4*m)]
    (ho : Odd m) : residueLaw (4*m) := by
  by_cases hm : m=1
  · exact residueLaw_congr (by omega : 4=4*m) finiteUniform_C4
  have hm1 : 1<m := by have := NeZero.ne m; omega
  by_cases hp : Nat.Prime (radical m)
  · have hpow : m=(radical m)^m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hq hd=>
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (radical_prime_cover (NeZero.ne m) hq hd))
    obtain ⟨h,he⟩ := radical_odd ho
    have hp' : Nat.Prime (2*h+1) := by rwa [he] at hp
    rw [he] at hpow
    cases hk : m.primeFactorsList.length with
    | zero => rw [hk,pow_zero] at hpow; omega
    | succ k =>
      rw [hk] at hpow
      cases k with
      | zero =>
        have hm' : m=2*h+1 := by simpa using hpow
        by_cases hp7 : 7≤2*h+1
        · exact residueLaw_congr (congrArg (fun n : ℕ=>4*n) hm'.symm)
            (finiteUniform_fourfold_prime h hp' hp7)
        · have hpp := hp'.two_le
          have hp35 : 2*h+1=3 ∨ 2*h+1=5 := by omega
          rcases hp35 with h3|h5
          · exact residueLaw_congr (by omega : 12=4*m) CyclePilotSixthCertificate.finiteUniform12
          · exact residueLaw_congr (by omega : 20=4*m) CyclePilotSixthCertificate.finiteUniform20
      | succ k =>
        have he' : (2*h+1)^(k+1)*(2*h+1)=m := by rw [← pow_succ]; exact hpow.symm
        letI : NeZero (4*((2*h+1)^(k+1)*(2*h+1))) := ⟨by rw [he']; exact NeZero.ne (4*m)⟩
        exact residueLaw_congr (congrArg (fun n : ℕ=>4*n) he')
          (finiteUniform_fourfold_power (h:=h) (k:=k+1) hp' (by omega))
  · exact finiteUniform_fourfold_mixed_radical hm1 ho hp

#print axioms finiteUniform_C4
#print axioms finiteUniform_all_fourfold
end CyclePilotPrimeList

