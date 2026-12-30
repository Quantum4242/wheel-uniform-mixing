import CyclePilotCorePrimePlan

/-! Turn the checked envelope into a physical construction. Only the
three early thresholds use the exceptional singleton moment. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget
set_option maxHeartbeats 1600000

def powers : Finset ℤ := {10,14,16,20}

theorem powers_ne : ∀ l∈powers,l≠0 := by decide

theorem powers_safe {p : ℕ} (hp : p.Prime) (h : 11≤p) :
    ∀ l∈powers,¬(p:ℤ)∣l := by
  by_cases he : p<21
  · have hs : ∀ i : Fin 21, i.val.Prime → 11 ≤ i.val → ∀ l∈powers, ¬(i.val:ℤ)∣l := by decide
    exact hs ⟨p,he⟩ hp h
  intro l hl
  have hr : 0<l ∧ l≤20 := (by decide : ∀ l∈powers,0<l ∧ l≤20) l hl
  intro hd
  have := Int.le_of_dvd hr.1 hd
  omega

theorem safe_need {m p : ℕ} (hp : p.Prime) (ha : 11≤p) :
    3∣m ∨ need (m*p) powers=∅ := by
  by_cases h : 3∣m
  · exact Or.inl h
  have hn : ¬3∣p := fun e=>Nat.not_prime_of_dvd_of_lt e (by decide) (by omega) hp
  exact Or.inr (by simp [need,Nat.prime_three.dvd_mul,h,hn])

theorem early {a b L : ℕ} {ρ τ : ℚ} (next : Finish b L τ powers) (hmL : 1<L)
    (g : Gap a b) (h : (a:ℤ)-3∈powers) (ha : 17≤a) (hl : 3≤ρ) (hu : ρ≤5)
    (ht : ρ≤τ) (hb : B a L ρ 5 ≤ τ) : Finish a L ρ powers := by
  intro m n _ _ hm ho H S hs hn
  by_cases mem : a∈S
  · obtain ⟨hp,_,hc⟩ := hs a mem
    let : NeZero a := ⟨hp.ne_zero⟩
    have ha' : (17:ℚ)≤a := by exact_mod_cast ha
    have hinv : (1:ℚ)/(a-5)≤1 := (div_le_one (by linarith)).mpr (by linarith)
    have W := H.bound (a:=a) (k:=1) hm ho (safe_need hp (by omega)) hp le_rfl hc hmL (by omega)
      (by decide) (by omega) (by norm_num; exact hl) (by norm_num; exact hu)
      (by norm_num at hinv ⊢; linarith) (by norm_num; exact hb) (fun hd _=>by simpa [need,hd] using h)
      (fun l hl=>powers_safe hp (by omega) l (need_sub _ _ hl))
    exact next (hm.trans (Nat.le_mul_of_pos_right m hp.pos)) (ho.mul (hp.odd_of_ne_two (by omega)))
      W _ (hs.remove mem (fun q hq=>(hs q hq).2.1) g) (split_product hn mem)
  · apply next hm ho (H.weaken ho (fun l hl=>powers_ne l (need_sub _ _ hl)) (by linarith) ht) S _ hn
    intro q hq
    obtain ⟨hp,hle,hc⟩ := hs q hq
    exact ⟨hp,g.next hp (lt_of_le_of_ne hle (by rintro rfl; contradiction)),hc⟩

private theorem advance {a b k : ℕ} {ρ τ E : ℚ}
    (hb : B a 4785 ρ E < τ)
    (hc : Gap a b ∧ 11≤a ∧ 2≤k ∧ 2*k+3<a ∧ 2*(k:ℚ)+3=E ∧
      2*(k:ℚ)+1≤ρ ∧ ρ≤E ∧ ρ≤9 ∧ 0<(a:ℚ)-(ρ+1/(a-E))-ρ)
    (next : Finish b 4785 τ ∅) : Finish a 4785 ρ ∅ := by
  obtain ⟨g,ha,hk,hka,rfl,hl,hu,h9,hg⟩ := hc
  exact Finish.take next g (by decide) (Nat.le_mul_of_pos_right _ (by omega))
    ha hk hka hl hu h9 hg hb.le

theorem late : Finish 31 2465 (1069/200) ∅ := by
  obtain ⟨_,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := lateBounds
  refine Finish.take (b:=37) (U:=4785) (τ:=5644/1000) (k:=2) ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [B])
  refine advance (b:=41) (k:=2) h2 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=43) (k:=2) h3 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=47) (k:=2) h4 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=53) (k:=2) h5 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=59) (k:=2) h6 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=61) (k:=2) h7 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=67) (k:=2) h8 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=71) (k:=2) h9 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=73) (k:=2) h10 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=79) (k:=3) h11 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=83) (k:=3) h12 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=89) (k:=3) h13 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=97) (k:=3) h14 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=101) (k:=3) h15 (by constructor <;> first | decide | norm_num) ?_
  refine advance (b:=103) (k:=3) h16 (by constructor <;> first | decide | norm_num) ?_
  intro m n _ _ hm ho H S hs hn
  exact Budget.tail (by norm_num at H ⊢; exact H) (by omega) ho S hs hn

/-- The last bracket has exact mean five. Keeping this value instead
of bounding both factors separately allows the previous order to be 85. -/
theorem finish29 : Finish 29 85 5 ∅ := by
  intro m n _ _ hm ho H S hs hn
  rw [need_empty] at H
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he] at hn
    subst n
    exact H.weaken ho (by simp) (by decide) (by decide)
  let p := S.min' he
  have mem := S.min'_mem he
  obtain ⟨hp,ha,hc⟩ := hs p mem
  let : NeZero p := ⟨hp.ne_zero⟩
  have hp' : (29:ℚ)≤p := by exact_mod_cast ha
  have hm' : (85:ℚ)≤m := by exact_mod_cast hm
  have hμ : exceptionMean p 5 5 7=5 := by
    unfold exceptionMean
    have hn : (p:ℚ)-5-7+5≠0 := by linarith
    field_simp
    ring
  have W := H.step (k:=2) (Q:=∅) (by omega) ho (Or.inr rfl) hp (by omega) hc
    (by decide) (by omega) (by norm_num) (by norm_num) (by norm_num; rw [hμ]; linarith)
    (by simp) (by simp)
  have ho' := ho.mul (hp.odd_of_ne_two (by omega))
  norm_num [hμ] at W
  apply late (le_trans (by decide : 2465≤85*29) (Nat.mul_le_mul hm ha)) ho' _ _
    (hs.remove mem (fun q hq=>S.min'_le q hq) (by decide)) (split_product hn mem)
  rw [need_empty]
  apply W.weaken ho' (by simp)
  · unfold nextReciprocal
    have h1 : 0<(p:ℚ)-5-5 := by linarith
    have h2 : 0<(p:ℚ)-5-1 := by linarith
    have h3 : 0<(p:ℚ)-5 := by linarith
    have h4 : 0<(m:ℚ)-1 := by linarith
    have h5 : 0<(p:ℚ) := by linarith
    positivity
  · unfold nextReciprocal
    have h1 : 0<(p:ℚ)-5-5 := by linarith
    have h2 : 0<(m:ℚ)-1 := by linarith
    have h3 : 0<(p:ℚ) := by linarith
    have hb : ((p:ℚ)-5)*(p-5-1)/(m-1) ≤ ((p:ℚ)-5)*(p-5-1)/84 :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by norm_num) (by linarith)
    have ht : (0:ℚ)≤((p:ℚ)-29)*((p:ℚ)+19) := mul_nonneg (by linarith) (by linarith)
    rw [← le_sub_iff_add_le',div_le_iff₀ (mul_pos h3 h1)]
    nlinarith only [hb,ht,hp']

theorem end_early {L : ℕ} {ρ : ℚ} (hm : 85≤L) (h : 0<ρ) (hle : ρ≤5) :
    Finish 29 L ρ powers := by
  intro m n _ _ hl ho H S hs hn
  apply finish29 (hm.trans hl) ho _ S hs hn
  rw [need_empty]
  exact Budget.weaken (ρ:=ρ) (HasMargin.thin H ∅ (empty_subset _)) ho (by simp) h hle

theorem finish17 : Finish 17 165 (18/5) powers := by
  refine early (b:=19) (τ:=402/100) ?_ (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [B])
  refine early (b:=23) (τ:=448/100) ?_ (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [B])
  exact early (b:=29) (τ:=5) (end_early (by decide) (by norm_num) le_rfl) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num [B])

#print axioms finish29
#print axioms powers_safe
#print axioms finish17
end CyclePilotCoreEnvelope
