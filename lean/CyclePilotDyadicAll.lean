import CyclePilotDuplicateRoot
import CyclePilotDyadicMixedQ7
import CyclePilotHighClassAll
import CyclePilotEightfoldAll
import CyclePilotSixteenPhysical
import CyclePilotAllFourfold

/-! Close the remaining dyadic orders through the same marked root.
The four small mixed radicals already have audited root data. -/
noncomputable section
namespace CyclePilotDyadicAll
open CyclePilotTuple CyclePilotPrimeList CyclePilotRadical CyclePilotCompactEightfold
open CyclePilotDuplicateTop CyclePilotDyadicMixedLargeUAM CyclePilotSixteenLift
variable {m : ℕ} [NeZero m]

private theorem large {N M : ℕ} [NeZero M] [NeZero N]
    (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hc : ∀p : ℕ,p.Prime → p∣M*N → p∣N)
    (hl : ∃ p : ℕ,p.Prime ∧ p∣N ∧ 11≤p) :
    residueLaw (8*(M*N)) ∧ residueLaw (32*(M*N)) := by
  obtain ⟨R⟩ := marked_root hoN hsq hl
  have hN : 3≤N := by
    obtain ⟨p,_,hd,hp⟩ := hl
    exact (show 3≤p by omega).trans (Nat.le_of_dvd (NeZero.pos N) hd)
  have he := (card_tuple (orderedPrimes N)).trans (ordered_product N hsq)
  exact ⟨finiteUniform_compact_root R hN hoN hsq hoM hc (by rw [he]; omega)
    (by rw [he]; omega) he (tupleChar _) (tupleChar _) (tupleChar_sym _) (tupleChar_sym _)
    (tupleChar_sep _) (tupleChar_sep _),
    finiteUniform_high_root 2 (by decide) R hN hoN hsq hoM hc he he
      (tupleChar _) (tupleChar _) (tupleChar_sym _) (tupleChar_sym _) (tupleChar_sep _) (tupleChar_sep _)⟩

private theorem mixed (hm : 1<m) (ho : Odd m) (hnp : ¬Nat.Prime (radical m)) :
    residueLaw (8*m) ∧ residueLaw (32*m) := by
  by_cases hl : ∃ p : ℕ,p.Prime ∧ p∣m ∧ 11≤p
  · obtain ⟨p,hp,hd,h11⟩ := hl
    have h := excess_mul_radical m
    let : NeZero (excess m) := ⟨fun e=>NeZero.ne m (by rw [←h,e,zero_mul])⟩
    have H := large (radical_odd ho) (radical_squarefree m) (excess_odd ho)
      (fun q hq hd=>radical_prime_cover (NeZero.ne m) hq (h ▸ hd))
      ⟨p,hp,radical_prime_cover (NeZero.ne m) hp hd,h11⟩
    exact ⟨residueLaw_congr (congrArg (8*·) h) H.1,residueLaw_congr (congrArg (32*·) h) H.2⟩
  have hd : radical m∣105 := by
    apply (Nat.prod_primeFactors_dvd_iff (by decide : 105≠0)).mpr
    intro p hp
    obtain ⟨pp,hpm,_⟩ := Nat.mem_primeFactors.mp hp
    have h3 : 3≤p := odd_prime_divisor_ge_three ho ⟨p,pp⟩ hpm
    have h11 : p<11 := lt_of_not_ge (fun h=>hl ⟨p,pp,hpm,h⟩)
    rw [Nat.mem_primeFactors_of_ne_zero (by decide)]
    exact ⟨pp,by interval_cases p <;> first | decide | norm_num at pp⟩
  have hb := Nat.le_of_dvd (by decide : 0<105) hd
  have hsmall : ∀ i : Fin 106, 1 < i.val → ¬i.val.Prime → i.val∣105 →
      i.val=15 ∨ i.val=21 ∨ i.val=35 ∨ i.val=105 := by decide
  rcases hsmall ⟨radical m,by omega⟩ (radical_gt_one hm) hnp hd with h|h|h|h
  · exact ⟨finiteUniform_eightfold_radical15 ho h,finiteUniform_high_radical15 2 (by decide) ho h⟩
  · exact ⟨finiteUniform_eightfold_radical21 ho h,finiteUniform_high_radical21 2 (by decide) ho h⟩
  · exact ⟨finiteUniform_eightfold_radical35 ho h,finiteUniform_high_radical35 2 (by decide) ho h⟩
  · exact ⟨finiteUniform_eightfold_radical105 ho h,finiteUniform_high_radical105 2 (by decide) ho h⟩

theorem middle (ho : Odd m) : residueLaw (8*m) ∧ residueLaw (16*m) ∧ residueLaw (32*m) := by
  by_cases he : m=1
  · subst m
    exact ⟨CyclePilotDyadicUAM.finiteUniform_dyadic 0,CyclePilotDyadicUAM.finiteUniform_dyadic 1,
      CyclePilotDyadicUAM.finiteUniform_dyadic 2⟩
  have hm : 1<m := by have := NeZero.ne m; omega
  by_cases hp : Nat.Prime (radical m)
  · have hpow : m=(radical m)^m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne m) (fun hq hd=>
        (Nat.prime_dvd_prime_iff_eq hq hp).mp (radical_prime_cover (NeZero.ne m) hq hd))
    obtain ⟨h,heq⟩ := radical_odd ho
    rw [heq] at hpow hp
    cases hk : m.primeFactorsList.length with
    | zero => rw [hk,pow_zero] at hpow; omega
    | succ k =>
      rw [hk,pow_succ] at hpow
      exact ⟨residueLaw_congr (congrArg (8*·) hpow.symm)
          (CyclePilotEightfoldAll.finiteUniform_all_eightfold hp),
        residueLaw_congr (congrArg (16*·) hpow.symm)
          (CyclePilotHigherDyadicUAM.finiteUniform_higher (a:=1) hp (by decide)),
        residueLaw_congr (congrArg (32*·) hpow.symm)
          (CyclePilotHigherDyadicUAM.finiteUniform_higher (a:=2) hp (by decide))⟩
  obtain ⟨h8,h32⟩ := mixed hm ho hp
  refine ⟨h8,finiteUniform_sixteen_large_prime ho ?_,h32⟩
  by_contra! hn
  have hd : radical m∣3 := by
    apply (Nat.prod_primeFactors_dvd_iff (by decide : 3≠0)).mpr
    intro p h
    obtain ⟨pp,hpm,_⟩ := Nat.mem_primeFactors.mp h
    have h3 : 3≤p := odd_prime_divisor_ge_three ho ⟨p,pp⟩ hpm
    have h5 := hn p pp hpm
    rw [Nat.mem_primeFactors_of_ne_zero (by decide)]
    exact ⟨pp,by interval_cases p <;> first | decide | norm_num at pp⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h|h
  · exact (radical_gt_one hm).ne h.symm
  · exact hp (h.symm ▸ Nat.prime_three)

theorem finiteUniform_four_dvd (n : ℕ) [NeZero n] (hd : 4∣n) : residueLaw n := by
  obtain ⟨m,rfl⟩ := hd
  have hm : m≠0 := by intro h; exact NeZero.ne (4*m) (by rw [h,mul_zero])
  obtain ⟨a,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hm
  let : NeZero d := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  have e := congrArg (4*·) he
  rw [←mul_assoc] at e
  match a with
  | 0 => exact residueLaw_congr e.symm (finiteUniform_all_fourfold ho)
  | 1 => exact residueLaw_congr e.symm (middle ho).1
  | 2 => exact residueLaw_congr e.symm (middle ho).2.1
  | 3 => exact residueLaw_congr e.symm (middle ho).2.2
  | a+4 =>
    have he' : 8*2^(a+3)*d=4*m := by rw [e,pow_succ (2:ℕ) (a+3)]; ring
    exact residueLaw_congr he' (CyclePilotHighClass.finiteUniform_high_all _ (by omega) ho)

#print axioms middle
#print axioms finiteUniform_four_dvd
end CyclePilotDyadicAll
