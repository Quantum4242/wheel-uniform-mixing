import CyclePilotCorePrimeSchedule
import CyclePilotCoreDirectThirteen

/-! One three-exception introduction, then the common finite schedule.
A sixth-root seed suffices for every first prime above 13, since
p − 3 cannot be a multiple of 3. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin
variable {m n p : ℕ} [NeZero m] [NeZero n]

private theorem first_bound (m p : ℚ) (hm : 15≤m) (hp : 13≤p)
    (h : p=13 ∧ 33≤m ∨ 17≤p) :
    0<nextReciprocal p m 3 (exceptionMean p 3 3 5) ∧
    nextReciprocal p m 3 (exceptionMean p 3 3 5)<18/5 := by
  have h1 : 0<p := by linarith
  have h2 : 0<m-1 := by linarith
  have h3 : 0<p-6 := by linarith
  have h4 : 0<p-5 := by linarith
  have e : exceptionMean p 3 3 5=3 := by
    unfold exceptionMean
    have hn : p-3-5+3≠0 := by linarith
    field_simp
    ring
  rw [e]
  have r : nextReciprocal p m 3 3 =
      (3*(m-1)*p+(3*m+1)*(p-3)*(p-4))/((m-1)*p*(p-6)) := by
    unfold nextReciprocal
    rw [show p-3-3=p-6 by ring]
    field_simp
    ring
  rw [r]
  constructor
  · have h5 : 0<p-4 := by linarith
    have h6 : 0<p-3 := by linarith
    have hm0 : 0<m := by linarith
    positivity
  · rcases h with ⟨rfl,h⟩|h
    · apply (div_lt_iff₀ (show 0<(m-1)*13*(13-6) by linarith)).2; linarith
    · exact (initialE3 p m h hm).trans (by norm_num)

theorem first_prime [NeZero p] (hm : 15≤m) (ho : Odd m)
    (hp : p.Prime) (hp13 : 13≤p) (hc : m.Coprime p) (h : p=13 → 33≤m)
    (H : Budget m 3 (need m {(p:ℤ)-3})) : Budget (m*p) (18/5) (need (m*p) powers) := by
  have hp' : (13:ℚ)≤p := by exact_mod_cast hp13
  have hm' : (15:ℚ)≤m := by exact_mod_cast hm
  have ha : (p:ℚ)=13 ∧ (33:ℚ)≤m ∨ (17:ℚ)≤p := by
    by_cases he : p=13
    · exact Or.inl ⟨by exact_mod_cast he,by exact_mod_cast h he⟩
    · exact Or.inr (by exact_mod_cast Gap.next (a:=13) (b:=17) (by decide) hp (by omega))
  have hμ := (meanInterval (p:ℚ) 3 3 5 le_rfl (by norm_num) (by linarith)).2
  have W := H.step (k:=1) (by omega) ho (safe_need hp (by omega)) hp (by omega) hc (by decide) (by omega)
    (by norm_num) (by norm_num) (by norm_num; linarith) (fun hd _=>by simp [need,hd]) (fun l hl=>powers_safe hp (by omega) l (need_sub _ _ hl))
  norm_num at W
  have he := first_bound m p hm' hp' ha
  exact W.weaken (ho.mul (hp.odd_of_ne_two (by omega))) (fun l hl=>powers_ne l (need_sub _ _ hl)) he.1 he.2.le

theorem finish13 : Finish 13 165 3 powers := by
  intro m n _ _ hm ho H S hs hn
  by_cases he : 13∈S
  · have hi := HasMargin.thin H (need m {(13:ℤ)-3}) (by unfold need; split <;> decide)
    have W := first_prime (p:=13) (by omega) ho (by decide) le_rfl
      (hs 13 he).2.2 (by omega) hi
    exact finish17 (by omega) (ho.mul (by decide : Odd 13)) W _
      (hs.remove he (fun q hq=>(hs q hq).2.1) (by decide)) (split_product hn he)
  · apply finish17 hm ho (H.weaken ho (fun l hl=>powers_ne l (need_sub _ _ hl)) (by norm_num) (by norm_num)) S _ hn
    intro p hp
    obtain ⟨pp,hle,hc⟩ := hs p hp
    exact ⟨pp,Gap.next (a:=13) (by decide) pp (by by_contra! h; exact he ((show p=13 by omega) ▸ hp)),hc⟩

theorem start_sixth {J : Type} [Fintype J] {δ : ℝ}
    (A : CoreMarginLaw m J δ 6) (hδ : 1/3≤δ) (hm : 15≤m) (ho : Odd m) (hd : 3∣m)
    (S : Finset ℕ) (hs : Fresh 13 m S) (h13 : 13∈S → 33≤m)
    (hn : n=m*∏ q∈S,q) : Budget n 9 ∅ := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp only [h,prod_empty,mul_one] at hn
    subst n
    exact (HasMargin.ofLaw (ofCore A ∅ (by simp))).retarget ho (by simp) _
      (by norm_num) (by norm_num; linarith)
  let p := S.min' h
  have mem : p∈S := S.min'_mem h
  obtain ⟨hp,hp13,hc⟩ := hs p mem
  let : NeZero p := ⟨hp.ne_zero⟩
  have h6 : ¬(6:ℤ)∣(p:ℤ)-3 := by
    have h3 : ¬3∣p := fun e=>Nat.not_prime_of_dvd_of_lt e (by decide) (by omega) hp
    omega
  have T := HasMargin.ofLaw (ofCore A {(p:ℤ)-3} (by simpa using h6))
  have B : Budget m 3 {(p:ℤ)-3} :=
    T.retarget ho (by simp; omega) _ (by norm_num) (by norm_num; exact hδ)
  have W := first_prime hm ho hp hp13 hc (fun e=>h13 (e ▸ mem)) (by simpa [need,hd] using B)
  exact finish17 (le_trans (by decide : 165≤15*13) (Nat.mul_le_mul hm hp13))
    (ho.mul (hp.odd_of_ne_two (by omega))) W _
    (hs.remove mem (fun q hq=>S.min'_le q hq) (by decide)) (split_product hn mem)

#print axioms first_prime
#print axioms finish13
#print axioms start_sixth
end CyclePilotCoreEnvelope
