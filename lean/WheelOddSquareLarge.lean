import WheelSquareExcessThree

noncomputable section
namespace WheelOddSquareLarge
open Finset WheelOddFamilies WheelSquareBudget WheelSquareResidue WheelSquareExcessThree CyclePilotRadical CyclePilotPrimeList
variable {n s l:ℕ} [NeZero n] [NeZero s]

theorem radical_ne_three (hs:12≤s) (hN:n+1=s^2) : radical n≠3 := by
  intro hr
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show s-1≠1 by omega)
  obtain ⟨r,hp',hd'⟩ := Nat.exists_prime_and_dvd (show s+1≠1 by omega)
  have hpd:p∣n := by rw [← adjacent_factors (by omega) hN]; exact dvd_mul_of_dvd_left hd _
  have hrd:r∣n := by rw [← adjacent_factors (by omega) hN]; exact dvd_mul_of_dvd_right hd' _
  have h3p := radical_prime_cover (NeZero.ne n) hp hpd
  have h3r := radical_prime_cover (NeZero.ne n) hp' hrd
  rw [hr] at h3p h3r
  have hpe := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp h3p
  have hre := (Nat.prime_dvd_prime_iff_eq hp' (by decide:Nat.Prime 3)).mp h3r
  subst p; subst r
  have h := Nat.dvd_sub hd' hd
  rw [show s+1-(s-1)=2 by omega] at h
  exact (by decide : ¬3∣2) h

/-- Complete large odd square-order existence, including repeated prime
factors. This is an actual finite law, with arbitrary waiting-time lower
bound, and not a conditional interpolation certificate. -/
theorem all_large_square (hs:12≤s) (he:s=2*l+2) (hN:n+1=s^2)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  have hn:9≤n := by nlinarith
  have ho:Odd n := by
    have hsEven:Even s := ⟨l+1,by omega⟩
    have hEven : Even (n+1) := ⟨2*(l+1)^2, by rw [hN,he]; ring⟩
    exact Nat.not_even_iff_odd.mp (by intro h; exact (Nat.not_even_iff_odd.mpr (h.add_odd (by decide : Odd 1))) hEven)
  have hprod := excess_mul_radical n
  have hM0 : excess n≠0 := by intro h; rw [h,zero_mul] at hprod; omega
  have hoM := excess_odd ho
  have hdM : excess n∣n := ⟨radical n,hprod.symm⟩
  by_cases hM1:excess n=1
  · have hsq:Squarefree n := by rw [hM1,one_mul] at hprod; exact hprod ▸ radical_squarefree n
    exact squarefree_all ho hsq hs he hN B hB
  by_cases h3:3∣n
  · have hother:∃p:ℕ,p.Prime∧p∣n∧5≤p := by
      by_contra h
      have hpf:n.primeFactors={3} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hp'
          have hh:=Nat.mem_primeFactors.mp hp'
          rcases odd_prime_ge_five_or_three ho ⟨p,hh.1⟩ hh.2.1 with h'|h'
          · exact h'
          · exact False.elim (h ⟨p,hh.1,hh.2.1,h'⟩)
        · intro h'; subst p
          exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h3⟩
      have hr:radical n=3 := by rw [radical,hpf,Finset.prod_singleton]
      exact radical_ne_three hs hN hr
    by_cases hM3:excess n=3
    · have h7:∃p:ℕ,p.Prime∧p∣n∧7≤p := by
        by_contra h7
        have h5:5∣n := by
          obtain ⟨p,hp,hd,h5⟩ := hother
          have hlt:p<7 := by by_contra! h; exact h7 ⟨p,hp,hd,h⟩
          have h':p=5 := by
            have he':p=5∨p=6 := by omega
            rcases he' with h|h
            · exact h
            · rw [h] at hp; exact False.elim ((by decide:¬Nat.Prime 6) hp)
          exact h' ▸ hd
        have hpf:n.primeFactors={3,5} := by
          ext p
          simp only [Finset.mem_insert,Finset.mem_singleton]
          constructor
          · intro h
            have hh:=Nat.mem_primeFactors.mp h
            rcases odd_prime_ge_five_or_three ho ⟨p,hh.1⟩ hh.2.1 with h'|h'
            · exact Or.inl h'
            · right
              change 5≤p at h'
              have hlt:p<7 := by by_contra! h; exact h7 ⟨p,hh.1,hh.2.1,h⟩
              have he':p=5∨p=6 := by omega
              rcases he' with h|h
              · exact h
              · exact False.elim ((by decide:¬Nat.Prime 6) (h ▸ hh.1))
          · rintro (rfl|rfl)
            · exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h3⟩
            · exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h5⟩
        have hr:radical n=15 := by rw [radical,hpf]; decide
        rw [hM3,hr] at hprod
        nlinarith
      exact square_ternary_excess_three (by omega) ho h3 hM3 h7 hs he hN B hB
    · have hM5:5≤excess n := by obtain ⟨k,hk⟩:=hoM; omega
      exact square_ternary_excess (by omega) ho hM5 hs he hN h3 hother B hB
  · have hmin (p:ℕ) (hp:p.Prime) (hd:p∣n) : 5≤p := by
      rcases odd_prime_ge_five_or_three ho ⟨p,hp⟩ hd with h|h
      · change p=3 at h; exact False.elim (h3 (h ▸ hd))
      · exact h
    have hM5:5≤excess n := (hmin _ (Nat.minFac_prime hM1)
      ((Nat.minFac_dvd (excess n)).trans hdM)).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) (Nat.minFac_dvd _))
    exact square_all_large_excess (by omega) ho hM5 hs he hN hmin B hB

#print axioms radical_ne_three
#print axioms all_large_square
end WheelOddSquareLarge

namespace WheelOddSquareLarge
open WheelOddFamilies

/-- The entire odd-rim family now reduces to four exceptional resonant
sizes (and the separately proved K4). -/
theorem odd_except_four {n:ℕ} [NeZero n] (hn:5≤n) (ho:Odd n)
    (h15:n≠15) (h35:n≠35) (h63:n≠63) (h99:n≠99)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases hns: IsSquare (n+1)
  · obtain ⟨s,hs⟩ := hns
    have hN:n+1=s^2 := by simpa [pow_two] using hs
    have hsEven:Even s := by
      by_contra h
      have hodd := Nat.not_even_iff_odd.mp h
      have he:Even (n+1) := ho.add_odd (by decide:Odd 1)
      have hodd' : Odd (s^2) := hodd.pow
      exact (Nat.not_even_iff_odd.mpr hodd') (hN ▸ he)
    have hs4:4≤s := by
      obtain ⟨k,hk⟩ := hsEven
      by_contra! h
      have h0:s=0∨s=2 := by omega
      rcases h0 with h0|h0 <;> rw [h0] at hN <;> norm_num at hN <;> omega
    have hs12:12≤s := by
      by_contra! h
      obtain ⟨k,hk⟩ := hsEven
      have hs':s=4∨s=6∨s=8∨s=10 := by omega
      rcases hs' with hs'|hs'|hs'|hs' <;> rw [hs'] at hN <;> norm_num at hN <;> omega
    letI : NeZero s := ⟨by omega⟩
    obtain ⟨k,hk⟩ := hsEven
    exact all_large_square (l:=k-1) hs12 (by omega) hN B hB
  · exact WheelSmall.all_odd_nonsquare hn ho hns B hB

#print axioms odd_except_four
end WheelOddSquareLarge
