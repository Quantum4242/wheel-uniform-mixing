import WheelDyadicMixedRootExists
import CyclePilotDyadicAll

noncomputable section
namespace WheelDyadicMixedAllExists
open scoped BigOperators
open Finset WheelOddFamilies WheelDyadicPackExists WheelDyadicPackSources WheelDyadicMixedRootExists CyclePilotTuple CyclePilotPrimeList CyclePilotRadical CyclePilotCompactEightfold CyclePilotSixteenLift CyclePilotDuplicateTop

theorem packed_congr {n n' card card':ℕ} [NeZero n] [NeZero n'] (h:n=n') (hc:card=card')
    (P:Nonempty (Packed n card)) : Nonempty (Packed n' card') := by subst n'; subst card'; exact P

variable {M N:ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]

theorem sixteen_tuple (hN:3≤N) (hoN:Odd N) (hsq:Squarefree N) (hoM:Odd M)
    (hc:∀ p:ℕ,Nat.Prime p→p∣M*N→p∣N) (B:CyclePilotSixteenMixed.Basic (orderedPrimes N))
     : Nonempty (Packed (16*(M*N)) (7*(M*N))) := by
  classical
  let F:=Tuple (orderedPrimes N)
  have hFc:Fintype.card F=N := (card_tuple (orderedPrimes N)).trans (ordered_product N hsq)
  have hcard:Fintype.card ((F×ZMod 7)×ZMod M)=7*N*M := by simp only [Fintype.card_prod,ZMod.card,hFc]; ring
  have hm0:0<M := NeZero.pos M
  have hm:3≤M*N := hN.trans (Nat.le_mul_of_pos_left N hm0)
  have h1:1<Fintype.card ((F×ZMod 7)×ZMod M) := by rw [hcard]; nlinarith
  have h2:Fintype.card ((F×ZMod 7)×ZMod M)<4*2^1*(M*N)-1 := by
    rw [hcard]
    have hh:7*N*M+M*N=8*(M*N) := by ring
    norm_num; omega
  have hodd:Odd (Fintype.card ((F×ZMod 7)×ZMod M)) := by rw [hcard]; exact ((by decide:Odd 7).mul hoN).mul hoM
  have hcard' : Fintype.card ((F×ZMod 7)×ZMod M)=7*(M*N) := by rw [hcard]; ring
  have hodd' : Odd (7*(M*N)) := (by decide:Odd 7).mul (hoM.mul hoN)
  exact packed_mixed (a:=1) (m:=M*N) (hoM.mul hoN)
    (CyclePilotSixteenLift.pack (CyclePilotSixteenLift.lift (tupleRoot hoN hsq B) hoN hsq hoM hc))
    hcard' hcard' (by omega) hodd'

/-- The entire 8/≥32 mixed odd-core family from the same compact marked
root. The four small radicals are data already certified in CycleUAM. -/
theorem mixed_other (a m:ℕ) [NeZero m] (ha:a=0∨2≤a) (hm:1<m) (ho:Odd m) (hnp:¬Nat.Prime (radical m))
     : Nonempty (Packed (8*2^a*m) (cardSize a m)) := by
  classical
  have he:=excess_mul_radical m
  letI : NeZero (excess m) := ⟨fun e=>NeZero.ne m (by rw [←he,e,zero_mul])⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [he]; exact NeZero.ne m⟩
  have hc : ∀ p:ℕ,Nat.Prime p→p∣excess m*radical m→p∣radical m := fun p hp hd=>radical_prime_cover (NeZero.ne m) hp (he ▸ hd)
  apply packed_congr (congrArg (fun u:ℕ=>8*2^a*u) he) (congrArg (cardSize a) he)
  by_cases hl:∃ p:ℕ,p.Prime∧p∣m∧11≤p
  · obtain ⟨p,hp,hd,h11⟩ := hl
    have hl' :∃ p:ℕ,p.Prime∧p∣radical m∧11≤p := ⟨p,hp,radical_prime_cover (NeZero.ne m) hp hd,h11⟩
    obtain ⟨R⟩ := marked_root (radical_odd ho) (radical_squarefree m) hl'
    have hN:3≤radical m := (show 3≤p by omega).trans (Nat.le_of_dvd (NeZero.pos _) (radical_prime_cover (NeZero.ne m) hp hd))
    have hf := (card_tuple (orderedPrimes (radical m))).trans (ordered_product (radical m) (radical_squarefree m))
    exact compact_root a ha R hN (radical_odd ho) (radical_squarefree m) (excess_odd ho) hc hf hf
  · have hd:radical m∣105 := by
      apply (Nat.prod_primeFactors_dvd_iff (by decide:105≠0)).mpr
      intro p hp
      obtain ⟨pp,hpm,_⟩ := Nat.mem_primeFactors.mp hp
      have h3:3≤p := odd_prime_divisor_ge_three ho ⟨p,pp⟩ hpm
      have h11:p<11 := lt_of_not_ge (fun h=>hl ⟨p,pp,hpm,h⟩)
      rw [Nat.mem_primeFactors_of_ne_zero (by decide)]
      exact ⟨pp,by interval_cases p <;> first | decide | norm_num at pp⟩
    have hb:=Nat.le_of_dvd (by decide:0<105) hd
    have hsmall : ∀ i : Fin 106, 1 < i.val → ¬i.val.Prime → i.val ∣ 105 → i.val = 15 ∨ i.val = 21 ∨ i.val = 35 ∨ i.val = 105 := by decide
    rcases hsmall ⟨radical m,by omega⟩ (radical_gt_one hm) hnp hd with h|h|h|h
    · change radical m = 15 at h
      have e : excess m*15=excess m*radical m := by rw [h]
      letI : NeZero (excess m*15) := ⟨by rw [e,he]; exact NeZero.ne m⟩
      apply packed_congr (congrArg (fun n:ℕ=>8*2^a*n) e) (congrArg (cardSize a) e)
      exact compact_root (M:=excess m) a ha data15 (by decide) (by decide) (by change Squarefree (3*5); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 5)]; exact ⟨(by decide:Nat.Prime 3).squarefree,(by decide:Nat.Prime 5).squarefree⟩) (excess_odd ho)
        (by simpa only [h] using hc) (by decide) (by decide)
    · change radical m = 21 at h
      have e : excess m*21=excess m*radical m := by rw [h]
      letI : NeZero (excess m*21) := ⟨by rw [e,he]; exact NeZero.ne m⟩
      apply packed_congr (congrArg (fun n:ℕ=>8*2^a*n) e) (congrArg (cardSize a) e)
      exact compact_root (M:=excess m) a ha data21 (by decide) (by decide) (by change Squarefree (3*7); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 7)]; exact ⟨(by decide:Nat.Prime 3).squarefree,(by decide:Nat.Prime 7).squarefree⟩) (excess_odd ho)
        (by simpa only [h] using hc) (by decide) (by decide)
    · change radical m = 35 at h
      have e : excess m*35=excess m*radical m := by rw [h]
      letI : NeZero (excess m*35) := ⟨by rw [e,he]; exact NeZero.ne m⟩
      apply packed_congr (congrArg (fun n:ℕ=>8*2^a*n) e) (congrArg (cardSize a) e)
      exact compact_root (M:=excess m) a ha data35 (by decide) (by decide) (by change Squarefree (5*7); rw [Nat.squarefree_mul (by decide : Nat.Coprime 5 7)]; exact ⟨(by decide:Nat.Prime 5).squarefree,(by decide:Nat.Prime 7).squarefree⟩) (excess_odd ho)
        (by simpa only [h] using hc) (by decide) (by decide)
    · change radical m = 105 at h
      have e : excess m*105=excess m*radical m := by rw [h]
      letI : NeZero (excess m*105) := ⟨by rw [e,he]; exact NeZero.ne m⟩
      apply packed_congr (congrArg (fun n:ℕ=>8*2^a*n) e) (congrArg (cardSize a) e)
      exact compact_root (M:=excess m) a ha data105 (by decide) (by decide) (by change Squarefree (3*(5*7)); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 (5*7)),Nat.squarefree_mul (by decide:Nat.Coprime 5 7)]; exact ⟨(by decide:Nat.Prime 3).squarefree,(by decide:Nat.Prime 5).squarefree,(by decide:Nat.Prime 7).squarefree⟩) (excess_odd ho)
        (by simpa only [h] using hc) (by decide) (by decide)

/-- A mixed odd core necessarily has a prime ≥5, giving the existing
sixteenfold basic root. -/
theorem mixed_sixteen (m:ℕ) [NeZero m] (hm:1<m) (ho:Odd m) (hnp:¬Nat.Prime (radical m))
     : Nonempty (Packed (16*m) (7*m)) := by
  classical
  have hlarge:∃ p:ℕ,p.Prime∧p∣m∧5≤p := by
    by_contra! hn
    have hd : radical m∣3 := by
      apply (Nat.prod_primeFactors_dvd_iff (by decide:3≠0)).mpr
      intro p h
      obtain ⟨pp,hpm,_⟩ := Nat.mem_primeFactors.mp h
      have h3:3≤p := odd_prime_divisor_ge_three ho ⟨p,pp⟩ hpm
      have h5:=hn p pp hpm
      rw [Nat.mem_primeFactors_of_ne_zero (by decide)]
      exact ⟨pp,by interval_cases p <;> first | decide | norm_num at pp⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h|h
    · exact (radical_gt_one hm).ne h.symm
    · exact hnp (h.symm ▸ Nat.prime_three)
  obtain ⟨p,hp,hd,h5⟩ := hlarge
  have he:=excess_mul_radical m
  letI : NeZero (excess m) := ⟨fun e=>NeZero.ne m (by rw [←he,e,zero_mul])⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [he]; exact NeZero.ne m⟩
  letI : NeZero (16*(excess m*radical m)) := ⟨by rw [he]; positivity⟩
  have hpd : p∣radical m := radical_prime_cover (NeZero.ne m) hp hd
  have hN : 3≤radical m := (show 3≤p by omega).trans (Nat.le_of_dvd (NeZero.pos _) hpd)
  obtain ⟨B⟩ := basic_exists (radical_odd ho) ⟨p,hp,hpd,h5⟩
  exact packed_congr (congrArg (fun u:ℕ=>16*u) he) (congrArg (fun u:ℕ=>7*u) he)
    (sixteen_tuple hN (radical_odd ho) (radical_squarefree m) (excess_odd ho)
      (fun p hp hd=>radical_prime_cover (NeZero.ne m) hp (he ▸ hd)) B)

theorem mixed (a m:ℕ) [NeZero m] (hm:1<m) (ho:Odd m) (hnp:¬Nat.Prime (radical m)) :
    Nonempty (Packed (8*2^a*m) (cardSize a m)) := by
  by_cases ha:a=1
  · subst a; simpa [cardSize,show m≠1 by omega] using mixed_sixteen m hm ho hnp
  · exact mixed_other a m (by omega) hm ho hnp

#print axioms mixed
#print axioms mixed_other
#print axioms sixteen_tuple
end WheelDyadicMixedAllExists
