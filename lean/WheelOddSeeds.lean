import WheelOddNonsquare

noncomputable section
namespace WheelOddSeeds
open scoped BigOperators
open WheelOddFamilies

/-- Exact small harmonic labels from archived polynomial functional
certificates. We check the stronger direct prime-fiber criterion. -/
def f9 (j:ZMod 9) : ZMod 5 := ([4,4,1,3,0,0,3,1,4]:List (ZMod 5))[j.val]!
def f45 (j:ZMod 45) : ZMod 41 :=
  ([13,13,20,31,37,7,21,9,8,29,12,39,25,19,36,14,33,2,26,6,22,32,24,24,32,22,6,26,2,33,14,36,19,25,39,12,29,8,9,21,7,37,31,20,13]:List (ZMod 41))[j.val]!

private theorem f9_sym : ∀ j:ZMod 9,f9 (-j)=f9 j := by decide
private theorem f9_sep : ∀ i j:ZMod 9,i≠0→j≠0→i≠j→i≠ -j→f9 i≠f9 j := by decide
private theorem f9_fibre : ∀ j:ZMod 9,∑ l:Fin 3,f9 (j+(l:ℕ) • (3:ZMod 9))=0 := by decide
private theorem f45_sym : ∀ j:ZMod 45,f45 (-j)=f45 j := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
private theorem f45_sep : ∀ i j:ZMod 45,i≠0→j≠0→i≠j→i≠ -j→f45 i≠f45 j := by decide
private theorem f45_fibre3 : ∀ j:ZMod 45,∑ l:Fin 3,f45 (j+(l:ℕ) • (15:ZMod 45))=0 := by decide
private theorem f45_fibre5 : ∀ j:ZMod 45,∑ l:Fin 5,f45 (j+(l:ℕ) • (9:ZMod 45))=0 := by decide

theorem nine_lateLaw (B:ℝ) (hB:0≤B) : lateLaw 9 B := by
  apply from_harmonic (by decide) (by decide) _ B hB f9 f9_sym _ f9_sep
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
  · rintro ⟨a,ha⟩
    have h : a≤3 := by by_contra! h; nlinarith
    interval_cases a <;> norm_num at ha
  · intro p hp hd j
    have he:p=3 := by
      have h := hp.dvd_mul.mp (show p∣3*3 from hd)
      exact (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp (h.elim id id)
    subst p
    exact f9_fibre j

theorem fortyfive_lateLaw (B:ℝ) (hB:0≤B) : lateLaw 45 B := by
  apply from_harmonic (by decide) (by decide) _ B hB f45 f45_sym _ f45_sep
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
  · rintro ⟨a,ha⟩
    have h : a≤6 := by by_contra! h; nlinarith
    interval_cases a <;> norm_num at ha
  · intro p hp hd j
    rcases hp.dvd_mul.mp (show p∣9*5 from hd) with h|h
    · have h' := hp.dvd_mul.mp (show p∣3*3 from h)
      have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp (h'.elim id id)
      subst p
      exact f45_fibre3 j
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 5)).mp h
      subst p
      exact f45_fibre5 j

theorem odd_nonsquare_ge_nine {n:ℕ} [NeZero n] (hn:9≤n) (ho:Odd n)
    (hns:¬IsSquare (n+1)) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases h9:n=9
  · exact (lateLaw_congr h9 B).mpr (nine_lateLaw B hB)
  by_cases h45:n=45
  · exact (lateLaw_congr h45 B).mpr (fortyfive_lateLaw B hB)
  exact WheelOddNonsquare.odd_nonsquare_lateLaw (by obtain ⟨a,ha⟩:=ho; omega) ho hns h45 B hB

#print axioms nine_lateLaw
#print axioms fortyfive_lateLaw
#print axioms odd_nonsquare_ge_nine
end WheelOddSeeds

