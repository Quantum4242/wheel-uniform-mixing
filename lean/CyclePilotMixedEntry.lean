import CyclePilotConstantEmpty
import CyclePilotCorePrimeStart

/-! Fixed small roots enter the existing uniform finite schedule;
the no-three entry needs no distinguished moments. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem start_empty13 (hm : 33≤m) (ho : Odd m) (h3 : ¬3∣m)
    (H : Budget m 3 ∅) (S : Finset ℕ) (hs : Fresh 13 m S)
    (hn : n=m*∏ q∈S,q) : Budget n 9 ∅ := by
  rcases S.eq_empty_or_nonempty with e|e
  · simp [e] at hn
    subst n
    exact H.weaken ho (by simp) (by norm_num) (by norm_num)
  let p := S.min' e
  have mem := S.min'_mem e
  obtain ⟨hp,hp13,hc⟩ := hs p mem
  let : NeZero p := ⟨hp.ne_zero⟩
  have V := first_prime (by omega : 15≤m) ho hp hp13 hc (fun _=>hm)
    (by simpa [need,h3] using H)
  exact finish17 (le_trans (by decide : 165≤33*13) (Nat.mul_le_mul hm hp13))
    (ho.mul (hp.odd_of_ne_two (by omega))) V _
    (hs.remove mem (fun q hq=>S.min'_le q hq) (by decide)) (split_product hn mem)

theorem start_grid_known {J : Type} [Fintype J] {δ : ℝ} {p : ℕ} [NeZero p]
    (hm : 15≤m) (ho : Odd m) (h3 : ¬3∣m)
    (hp : p.Prime) (he : p=11 ∨ p=13) (hc : m.Coprime p)
    (L : FiniteMarginLaw m J δ ∅) (hr : ∀ a i,p • Additive.ofMul (L.phase a i)=0)
    (hδ : 2/5≤δ) (S : Finset ℕ) (hs : Fresh 13 (m*p) S)
    (hn : n=m*p*∏ q∈S,q) : Budget n 9 ∅ := by
  have hpp : 11≤p := by omega
  have W : Budget (m*p) 3 ∅ := by
    simpa [Budget] using initial_grid_empty hm ho hp he hc L hr hδ
  have h3p : ¬3∣p := fun e=>Nat.not_prime_of_dvd_of_lt e (by decide) (by omega) hp
  have h3' : ¬3∣m*p := by simp [Nat.prime_three.dvd_mul,h3,h3p]
  exact finish13 (le_trans (by decide : 165≤15*11) (Nat.mul_le_mul hm hpp))
    (ho.mul (hp.odd_of_ne_two (by omega))) (by simpa [need,h3'] using W) S hs hn

theorem start_grid11 {J : Type} [Fintype J] {δ : ℝ}
    (hm : 33≤m) (ho : Odd m) (h3 : ¬3∣m)
    (L : FiniteMarginLaw m J δ ∅) (hr : ∀ a i,11 • Additive.ofMul (L.phase a i)=0)
    (hδ : 2/5≤δ) (S : Finset ℕ) (hs : Fresh 11 m S)
    (hn : n=m*∏ p∈S,p) : Budget n 9 ∅ := by
  by_cases h11 : 11∈S
  · have W : Budget (m*11) 3 ∅ := by
      simpa [Budget] using initial_grid_empty (p:=11) (by omega) ho (by decide) (Or.inl rfl)
        (hs 11 h11).2.2 L hr hδ
    have h3' : ¬3∣m*11 := by simp [Nat.prime_three.dvd_mul,h3]
    exact finish13 (le_trans (by decide : 165≤33*11) (Nat.mul_le_mul_right 11 hm))
      (ho.mul (by decide : Odd 11)) (by simpa [need,h3'] using W) _
      (hs.remove h11 (fun q hq=>(hs q hq).2.1) (by decide)) (split_product hn h11)
  have hs' : Fresh 13 m S := by
    intro p hp
    obtain ⟨pp,hle,hc⟩ := hs p hp
    exact ⟨pp,Gap.next (a:=11) (by decide) pp (by by_contra! h; exact h11 ((show p=11 by omega) ▸ hp)),hc⟩
  exact start_empty13 hm ho h3
    ((HasMargin.ofLaw L).retarget ho (by simp) _ (by norm_num) (by norm_num; linarith))
    S hs' hn

#print axioms start_empty13
#print axioms start_grid_known
#print axioms start_grid11
end CyclePilotCoreEnvelope
