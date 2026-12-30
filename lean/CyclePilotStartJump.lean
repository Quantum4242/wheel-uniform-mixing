import CyclePilotCorePrimeStart

/-! Exact starting jumps for all large entries.  The reciprocal formula
is bounded before the common suffix, keeping the order loss separate. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget

private theorem jump_bound (m p L a τ : ℚ) (hm : L≤m) (hL : 1<L)
    (hp : a≤p) (ha : 6<a)
    (hu : 0≤(τ-3)*(L-1)-4)
    (hbase : 0≤((τ-3)*(L-1)-4)*a*(a-6)+4*a-(36*(L-1)+48)) :
    0<nextReciprocal p m 3 (exceptionMean p 3 3 5) ∧
      nextReciprocal p m 3 (exceptionMean p 3 3 5)≤τ := by
  have hμ : exceptionMean p 3 3 5=3 := by
    unfold exceptionMean
    have hn : p-3-5+3≠0 := by linarith
    field_simp
    ring
  have hpp : 0<p := by linarith
  have hp3 : 0<p-3 := by linarith
  have hp4 : 0<p-4 := by linarith
  have hp6 : 0<p-6 := by linarith
  have hm1 : 0<m-1 := by linarith
  have hL1 : 0<L-1 := by linarith
  rw [hμ]
  have he : nextReciprocal p m 3 3 =
      3+4*(9+(p-3)*(p-4)/(m-1))/(p*(p-6)) := by
    unfold nextReciprocal
    norm_num
    ring
  rw [he]
  constructor
  · apply add_pos_of_pos_of_nonneg (by norm_num)
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by norm_num)
      (div_nonneg (mul_nonneg hp3.le hp4.le) hm1.le))) (mul_nonneg hpp.le hp6.le)
  have hq : (p-3)*(p-4)/(m-1) ≤ (p-3)*(p-4)/(L-1) :=
    div_le_div_of_nonneg_left (by positivity) hL1 (by linarith)
  have hmono : a*(a-6)≤p*(p-6) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0≤p+a-6 by linarith)]
  have hmon := mul_le_mul_of_nonneg_left hmono hu
  have hcert : 0≤((τ-3)*(L-1)-4)*p*(p-6)+4*p-(36*(L-1)+48) := by
    nlinarith only [hbase,hmon,hp]
  have hkey : 4*(9+(p-3)*(p-4)/(L-1))/(p*(p-6)) =
      (36*(L-1)+4*(p-3)*(p-4))/((L-1)*p*(p-6)) := by
    field_simp
    <;> ring
  have hh : 4*(9+(p-3)*(p-4)/(L-1))/(p*(p-6)) ≤ τ-3 := by
    rw [hkey]
    apply (div_le_iff₀ (mul_pos (mul_pos hL1 hpp) hp6)).mpr
    nlinarith only [hcert]
  calc
    3+4*(9+(p-3)*(p-4)/(m-1))/(p*(p-6))
        ≤ 3+4*(9+(p-3)*(p-4)/(L-1))/(p*(p-6)) := by
          have hd1 := add_le_add_left hq (9:ℚ)
          have hd2 := mul_le_mul_of_nonneg_left hd1 (by norm_num : (0:ℚ)≤4)
          simpa [add_comm] using add_le_add_left (div_le_div_of_nonneg_right hd2 (mul_nonneg hpp.le hp6.le)) (3:ℚ)
    _ ≤ τ := by linarith

private theorem suffix23 : Finish 23 95 (21/5) powers := by
  exact early (b:=29) (τ:=5) (end_early (by decide) (by norm_num) le_rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [B])

private theorem suffix31 : Finish 31 87 (1251/250) ∅ := by
  exact Finish.take (b:=31) (k:=2) late (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [B])

private theorem suffix19 : Finish 19 119 (39/10) powers := by
  refine early (b:=23) (τ:=433/100) ?_ (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num [B])
  exact early (b:=29) (τ:=5) (end_early (by decide) (by norm_num) le_rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [B])

/-- Finish from a prime jump whenever the starting order and the first
unused prime meet one of four elementary numerical thresholds. -/
theorem start_jump {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (ho : Odd m) (hp : p.Prime) (hc : m.Coprime p)
    (hcase : (7≤m ∧ 17≤p) ∨ (5≤m ∧ 19≤p) ∨ (3≤m ∧ 29≤p) ∨ (25≤m ∧ 13≤p))
    (H : Budget m 3 (need m {(p:ℤ)-3}))
    (S : Finset ℕ) (hs : Fresh (p+1) (m*p) S)
    (hn : n=m*p*∏ q∈S,q) : Budget n 9 ∅ := by
  have hm : 1<m := by rcases hcase with h|h|h|h <;> omega
  have hp13 : 13≤p := by rcases hcase with h|h|h|h <;> omega
  have hpR : (13:ℚ)≤p := by exact_mod_cast hp13
  have hμ := (meanInterval (p:ℚ) 3 3 5 le_rfl (by norm_num) (by linarith)).2
  have W := H.step (k:=1) hm ho (safe_need hp (by omega)) hp (by omega) hc
    (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num; linarith)
    (fun hd _=>by simp [need,hd]) (fun l hl=>powers_safe hp (by omega) l (need_sub _ _ hl))
  norm_num at W
  have ho' := ho.mul (hp.odd_of_ne_two (by omega))
  rcases hcase with ⟨hm7,hp17⟩|⟨hm5,hp19⟩|⟨hm3,hp29⟩|⟨hm25,hp13⟩
  · obtain ⟨hr,hb⟩ := jump_bound m p 7 17 (39/10) (by exact_mod_cast hm7)
      (by norm_num) (by exact_mod_cast hp17) (by norm_num) (by norm_num) (by norm_num)
    have hW := W.weaken ho' (fun l hl=>powers_ne l (need_sub _ _ hl)) hr hb
    apply suffix19 (Nat.mul_le_mul hm7 hp17) ho' hW S _ hn
    intro q hq
    obtain ⟨hqP,hqge,hqC⟩ := hs q hq
    exact ⟨hqP,Gap.next (a:=17) (b:=19) (by decide) hqP (by omega),hqC⟩
  · obtain ⟨hr,hb⟩ := jump_bound m p 5 19 (21/5) (by exact_mod_cast hm5)
      (by norm_num) (by exact_mod_cast hp19) (by norm_num) (by norm_num) (by norm_num)
    have hW := W.weaken ho' (fun l hl=>powers_ne l (need_sub _ _ hl)) hr hb
    apply suffix23 (Nat.mul_le_mul hm5 hp19) ho' hW S _ hn
    intro q hq
    obtain ⟨hqP,hqge,hqC⟩ := hs q hq
    exact ⟨hqP,Gap.next (a:=19) (b:=23) (by decide) hqP (by omega),hqC⟩
  · obtain ⟨hr,hb⟩ := jump_bound m p 3 29 (1251/250) (by exact_mod_cast hm3)
      (by norm_num) (by exact_mod_cast hp29) (by norm_num) (by norm_num) (by norm_num)
    have hW := W.weaken ho' (fun l hl=>powers_ne l (need_sub _ _ hl)) hr hb
    apply suffix31 (Nat.mul_le_mul hm3 hp29) ho'
      (by simpa [Budget] using HasMargin.thin hW ∅ (empty_subset _)) S _ hn
    intro q hq
    obtain ⟨hqP,hqge,hqC⟩ := hs q hq
    exact ⟨hqP,Gap.next (a:=29) (b:=31) (by decide) hqP (by omega),hqC⟩

  · obtain ⟨hr,hb⟩ := jump_bound m p 25 13 (18/5) (by exact_mod_cast hm25)
      (by norm_num) (by exact_mod_cast hp13) (by norm_num) (by norm_num) (by norm_num)
    have hW := W.weaken ho' (fun l hl=>powers_ne l (need_sub _ _ hl)) hr hb
    apply finish17 (le_trans (by decide : 165≤25*13) (Nat.mul_le_mul hm25 hp13)) ho' hW S _ hn
    intro q hq
    obtain ⟨hqP,hqge,hqC⟩ := hs q hq
    exact ⟨hqP,Gap.next (a:=13) (b:=17) (by decide) hqP (by omega),hqC⟩

#print axioms start_jump
end CyclePilotCoreEnvelope
