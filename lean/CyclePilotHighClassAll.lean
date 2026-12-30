import CyclePilotHighClassPhysical
import CyclePilotHigherDyadicUAM
import CyclePilotDyadicUAM
noncomputable section
namespace CyclePilotHighClass
open CyclePilotPrimeList CyclePilotRadical
/-- Complete higher dyadic family including pure binary and ternary
odd parts, by the previously verified prime-power routes. -/
theorem finiteUniform_high_all (a : ℕ) (ha : 3≤a) {m : ℕ} [NeZero m]
    (ho : Odd m) : residueLaw (8*2^a*m) := by
  by_cases hm : m=1
  · have h : 2^(a+3)=8*2^a*m := by rw [hm,pow_add]; norm_num; ring
    exact residueLaw_congr h (CyclePilotDyadicUAM.finiteUniform_dyadic a)
  · by_cases hlarge : ∃p : ℕ,Nat.Prime p ∧ p∣m ∧ 5≤p
    · exact finiteUniform_high_large_prime a ha ho hlarge
    · have hp3 (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) : p=3 := by
        have hpge := odd_prime_divisor_ge_three ho ⟨p,hp⟩ hd
        change 3≤p at hpge
        have hp5 : ¬ 5≤p := fun he=>hlarge ⟨p,hp,hd,he⟩
        have h34 : p=3 ∨ p=4 := by omega
        rcases h34 with h|h
        · exact h
        · rw [h] at hp
          exact False.elim ((by decide : ¬Nat.Prime 4) hp)
      have hpow : m=3^m.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hp hd=>hp3 _ hp hd)
      cases hk : m.primeFactorsList.length with
      | zero => rw [hk,pow_zero] at hpow; exact False.elim (hm hpow)
      | succ k =>
        have he : 3^k*3=m := by rw [←pow_succ,←hk,←hpow]
        have he' : (2*1+1)^k*(2*1+1)=m := by simpa using he
        exact residueLaw_congr (congrArg (fun n : ℕ=>8*2^a*n) he')
          (CyclePilotHigherDyadicUAM.finiteUniform_higher (h:=1) (k:=k) (by decide) (by omega))
#print axioms finiteUniform_high_all
end CyclePilotHighClass
