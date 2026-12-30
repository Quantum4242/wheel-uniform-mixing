import CyclePilotStartOfExtend
import CyclePilotStartJump
import CyclePilotPrimeSeed
import CyclePilotMixedSeed25
import CyclePilotMixedSeed35
import CyclePilotMixedSeed175
import CyclePilotMixedSeed33
import CyclePilotMixedSeed39
import CyclePilotMixedSeed51
import CyclePilotMixedSeed57
import CyclePilotMixedSeed69
import CyclePilotMixedSeed99
import CyclePilotMixedSeed117
import CyclePilotMixedSeed55
import CyclePilotMixedSeed65
import CyclePilotMixedSeed77
import CyclePilotMixedSeed91
import CyclePilotMixedSeed85
import CyclePilotMixedSeed143

/-! Shared initial finite root laws and the exact first jump determine
all the remaining small-prime configurations. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin CyclePilotMixedStartGrid

private theorem primeP {m : ℕ} [NeZero m] (hp : m.Prime) (ho : Odd m) (P : Finset ℤ)
    (h : ∀ k∈P, ¬(m:ℤ)∣k) : Budget m 3 P :=
  (CyclePilotPrimeSeed.prime_hasMargin hp ho P h).retarget ho
    (fun k hk hz=>h k hk (hz.symm ▸ dvd_zero _)) _ (by norm_num) (by norm_num)

private theorem start_ternary_prime3 (p : ℕ) (hp : p.Prime) (h : 11≤p) :
    Budget 3 3 (need 3 {(p:ℤ)-3}) := by
  rw [need]
  simp only [dvd_refl,if_true]
  apply primeP (by decide) (by decide)
  intro k hk
  have he : k=(p:ℤ)-3 := by simpa using hk
  have h3 : ¬3∣p := fun e=>Nat.not_prime_of_dvd_of_lt e (by decide) (by omega) hp
  omega

private theorem start_ternary_prime9 (p : ℕ) (hp : p.Prime) (h : 11≤p) :
    Budget 9 3 (need 9 {(p:ℤ)-3}) := by
  simp only [need,show 3∣9 by decide,if_true]
  unfold Budget
  norm_num
  apply CyclePilotPrimeSeed.margin9
  intro k hk
  have he : k=(p:ℤ)-3 := by simpa using hk
  have h3 : ¬3∣p := fun e=>Nat.not_prime_of_dvd_of_lt e (by decide) (by omega) hp
  omega

theorem start3 : Start 11 3 := by
  apply start_of_extend (by decide) (primeP (by decide) (by decide) ∅ (by simp))
  intro p _ hp ha hc n _ S hs hn
  by_cases h29 : 29≤p
  · exact start_jump (by decide) hp hc (Or.inr (Or.inr (Or.inl ⟨by decide,h29⟩)))
      (start_ternary_prime3 p hp ha) S hs hn
  have e : p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed33 (by norm_num) S hs hn
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed39 (by norm_num) S hs hn
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed51 (by norm_num) S hs hn
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed57 (by norm_num) S hs hn
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed69 (by norm_num) S hs hn

theorem start9 : Start 11 9 := by
  apply start_of_extend (by decide)
    (by simpa [Budget] using CyclePilotPrimeSeed.margin9 ∅ (by simp))
  intro p _ hp ha hc n _ S hs hn
  by_cases h17 : 17≤p
  · exact start_jump (by decide) hp hc (Or.inl ⟨by decide,h17⟩)
      (start_ternary_prime9 p hp ha) S hs hn
  have e : p=11 ∨ p=13 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases e with rfl|rfl
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed99 (by norm_num) S hs hn
  · exact start_ternary_mixed (by decide) (by decide) (by decide) (by decide) seed117 (by norm_num) S hs hn

theorem start5 : Start 11 5 := by
  have H : Budget 5 3 ∅ := primeP (by decide) (by decide) ∅ (by simp)
  apply start_of_extend (by decide) H
  intro p _ hp ha hc n _ S hs hn
  by_cases h19 : 19≤p
  · exact start_jump (by decide) hp hc (Or.inr (Or.inl ⟨by decide,h19⟩))
      (by simpa [need,show ¬3∣5 by decide] using H) S hs hn
  have e : p=11 ∨ p=13 ∨ p=17 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases e with rfl|rfl|rfl
  · exact start_no3_mixed (by decide) (by decide) (by decide) (by decide) margin55 S hs hn
  · exact start_no3_mixed (by decide) (by decide) (by decide) (by decide) margin65 S hs hn
  · exact start_no3_mixed (by decide) (by decide) (by decide) (by decide) margin85 S hs hn

theorem start7 : Start 11 7 := by
  have H : Budget 7 3 ∅ := primeP (by decide) (by decide) ∅ (by simp)
  apply start_of_extend (by decide) H
  intro p _ hp ha hc n _ S hs hn
  by_cases h17 : 17≤p
  · exact start_jump (by decide) hp hc (Or.inl ⟨by decide,h17⟩)
      (by simpa [need,show ¬3∣7 by decide] using H) S hs hn
  have e : p=11 ∨ p=13 := by
    interval_cases p <;> first | decide | norm_num at hp
  rcases e with rfl|rfl
  · exact start_no3_mixed (by decide) (by decide) (by decide) (by decide) margin77 S hs hn
  · exact start_no3_mixed (by decide) (by decide) (by decide) (by decide) margin91 S hs hn

theorem start25 : Start 11 25 := by
  have H : Budget 25 3 ∅ := by simpa [Budget] using margin25
  apply start_of_extend (by decide) H
  intro p _ hp ha hc n _ S hs hn
  by_cases h11 : p=11
  · subst p
    exact start_grid_known (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      hc (ofCore seed25 ∅ (by simp)) seed25_root (by norm_num) S (hs.prime13 (by decide)) hn
  have h13 : 13≤p := Gap.next (a:=11) (by decide) hp (by omega)
  exact start_jump (by decide) hp hc (Or.inr (Or.inr (Or.inr ⟨by decide,h13⟩)))
    (by simpa [need,show ¬3∣25 by decide] using H) S hs hn

theorem start35 : Start 11 35 := by
  intro n _ S hs hn
  exact start_grid11 (by decide) (by decide) (by decide) (ofCore seed35 ∅ (by simp))
    seed35_root (by norm_num) S hs hn

theorem start175 : Start 11 175 := by
  intro n _ S hs hn
  exact start_grid11 (by decide) (by decide) (by decide) (ofCore seed175 ∅ (by simp))
    seed175_root (by norm_num) S hs hn

theorem start_large {m : ℕ} [NeZero m] (hm : m.Prime) (h11 : 11≤m) : Start m m := by
  have ho := hm.odd_of_ne_two (by omega)
  have h3 : ¬3∣m := fun h=>Nat.not_prime_of_dvd_of_lt h (by decide) (by omega) hm
  have H : Budget m 3 ∅ := primeP hm ho ∅ (by simp)
  apply start_of_extend ho H
  intro p _ hp hmp hc n _ S hs hn
  have hne : m≠p := by
    intro e
    subst p
    rw [Nat.coprime_self] at hc
    omega
  have hlt : m<p := lt_of_le_of_ne hmp hne
  by_cases h17 : 17≤p
  · exact start_jump ho hp hc (Or.inl ⟨by omega,h17⟩)
      (by simpa [need,h3] using H) S hs hn
  have he : p=13 := by
    interval_cases p <;> first | omega | norm_num at hp
  subst p
  have he : m=11 := by
    interval_cases m <;> first | omega | norm_num at hm
  subst m
  exact start_no3_mixed (by decide) (by decide) (by decide) (by decide) margin143 S hs hn

#print axioms start3
#print axioms start9
#print axioms start5
#print axioms start7
#print axioms start25
#print axioms start35
#print axioms start175
#print axioms start_large
end CyclePilotCoreEnvelope
