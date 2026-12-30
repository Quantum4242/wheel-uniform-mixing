import WheelPrime
import WheelExcessThree

noncomputable section
namespace WheelOddNonsquare
open WheelOddFamilies WheelPrime WheelExcessThree CyclePilotRadical CyclePilotPrimeList
variable {n:ℕ} [NeZero n]

/-- The odd nonsquare-order case is completely uniform except for the
small wheel rims 5, 7, 9 and the isolated excess-three rim 45. -/
theorem odd_nonsquare_lateLaw (hn:11≤n) (ho:Odd n) (hns:¬IsSquare (n+1))
    (h45:n≠45) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  by_cases hp:n.Prime
  · exact prime_lateLaw hp hn hns B hB
  have hprod := excess_mul_radical n
  have hM0 : excess n≠0 := by intro h; rw [h,zero_mul] at hprod; omega
  have hoM := excess_odd ho
  have hdM : excess n∣n := ⟨radical n,hprod.symm⟩
  have hs (h:excess n=1) : Squarefree n := by
    rw [h,one_mul] at hprod
    exact hprod ▸ radical_squarefree n
  by_cases h3:3∣n
  · by_cases hother : ∃p:ℕ,Nat.Prime p∧p∣n∧5≤p
    · by_cases hM1:excess n=1
      · exact ternary_squarefree (by omega) ho (hs hM1) hns h3 hother B hB
      · by_cases hM3:excess n=3
        · have h7 : ∃p:ℕ,Nat.Prime p∧p∣n∧7≤p := by
            by_contra h7
            have h5 : 5∣n := by
              obtain ⟨q,hq,hqd,hq5⟩ := hother
              have hq7 : q<7 := by by_contra! h; exact h7 ⟨q,hq,hqd,h⟩
              have hq' : q=5 := by
                have he:q=5∨q=6 := by omega
                rcases he with h|h
                · exact h
                · rw [h] at hq; exact False.elim ((by decide:¬Nat.Prime 6) hq)
              exact hq' ▸ hqd
            have hpf : n.primeFactors={3,5} := by
              ext p
              simp only [Finset.mem_insert,Finset.mem_singleton]
              constructor
              · intro h
                have hh:=Nat.mem_primeFactors.mp h
                rcases odd_prime_ge_five_or_three ho ⟨p,hh.1⟩ hh.2.1 with h3'|h5'
                · exact Or.inl h3'
                · right
                  change 5≤p at h5'
                  have hlt:p<7 := by by_contra! h; exact h7 ⟨p,hh.1,hh.2.1,h⟩
                  have he:p=5∨p=6 := by omega
                  rcases he with h|h
                  · exact h
                  · exact False.elim ((by decide:¬Nat.Prime 6) (h ▸ hh.1))
              · rintro (rfl|rfl)
                · exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h3⟩
                · exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h5⟩
            have hr:radical n=15 := by rw [radical,hpf]; decide
            rw [hM3,hr] at hprod
            exact h45 (by omega)
          exact late_ternary_excess_three (by omega) ho h3 hM3 h7 hns B hB
        · have hM5:5≤excess n := by obtain ⟨k,hk⟩:=hoM; omega
          exact ternary_excess (by omega) ho hM5 hns h3 hother B hB
    · have hpf : n.primeFactors={3} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hp'
          have hh:=Nat.mem_primeFactors.mp hp'
          rcases odd_prime_ge_five_or_three ho ⟨p,hh.1⟩ hh.2.1 with h|h
          · exact h
          · exact False.elim (hother ⟨p,hh.1,hh.2.1,h⟩)
        · intro h; subst p
          exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h3⟩
      have hr:radical n=3 := by rw [radical,hpf,Finset.prod_singleton]
      have hM5:5≤excess n := by
        rw [hr] at hprod
        obtain ⟨k,hk⟩:=hoM
        omega
      exact pure_ternary_excess ho hr hM5 hns B hB
  · have hmin (p:ℕ) (hp':p.Prime) (hd:p∣n) : 5≤p := by
      rcases odd_prime_ge_five_or_three ho ⟨p,hp'⟩ hd with h|h
      · change p=3 at h; exact False.elim (h3 (h ▸ hd))
      · exact h
    by_cases hM1:excess n=1
    · exact WheelClockArithmetic.squarefree_composite_nonsquare (by omega) ho (hs hM1) hp hmin hns B hB
    · have hM5:5≤excess n := hmin _ (Nat.minFac_prime hM1)
        ((Nat.minFac_dvd (excess n)).trans hdM) |>.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) (Nat.minFac_dvd _))
      exact all_large_excess (by omega) ho hM5 hns hmin B hB

#print axioms odd_nonsquare_lateLaw
end WheelOddNonsquare

