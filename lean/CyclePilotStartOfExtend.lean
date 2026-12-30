import CyclePilotMixedEntry

/-! Abstract the finite fresh-prime-set entry from each small half-order.
Only the first prime requires a special construction. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin

def Start (a m : ℕ) [NeZero m] : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : Finset ℕ), Fresh a m S →
    n=m*∏ p∈S,p → Budget n 9 ∅

theorem Fresh.mono {a b m : ℕ} {S : Finset ℕ} (H : Fresh b m S) (hab : a≤b) :
    Fresh a m S := fun p h=>⟨(H p h).1,hab.trans (H p h).2.1,(H p h).2.2⟩

theorem start_of_extend {a m : ℕ} [NeZero m] (ho : Odd m) (H : Budget m 3 ∅)
    (ext : ∀ p : ℕ, ∀ [NeZero p], p.Prime → a≤p → m.Coprime p → Start (p+1) (m*p)) :
    Start a m := by
  intro n _ S hs hn
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h] at hn
    subst n
    exact H.weaken ho (by simp) (by norm_num) (by norm_num)
  let p := S.min' h
  have mem := S.min'_mem h
  obtain ⟨hp,ha,hc⟩ := hs p mem
  let : NeZero p := ⟨hp.ne_zero⟩
  have hf : Fresh p m S := fun q hq=>⟨(hs q hq).1,S.min'_le q hq,(hs q hq).2.2⟩
  have hg : Gap p (p+1) := fun i hi=>False.elim (by have hh := i.isLt; omega)
  exact ext p hp ha hc _ (hf.remove mem (fun q hq=>S.min'_le q hq) hg) (split_product hn mem)

theorem Fresh.prime13 {a m : ℕ} {S : Finset ℕ} (H : Fresh a m S) (ha : 12≤a) : Fresh 13 m S := by
  intro q hq
  obtain ⟨hp,hb,hc⟩ := H q hq
  exact ⟨hp,Gap.next (a:=11) (by decide) hp (by omega),hc⟩

theorem start_no3_mixed {a m : ℕ} [NeZero m] (ho : Odd m) (h3 : ¬3∣m)
    (hm : 33≤m) (ha : 12≤a) (H : HasMargin m (1/3) ∅) :
    Start a m := by
  intro n _ S hs hn
  exact start_empty13 hm ho h3 (by simpa [Budget] using H) S (hs.prime13 ha) hn

theorem start_ternary_mixed {a m : ℕ} [NeZero m] {J : Type} [Fintype J] {δ : ℝ}
    (ho : Odd m) (h3 : 3∣m) (hm : 33≤m) (ha : 12≤a)
    (L : CoreMarginLaw m J δ 6) (hδ : 1/3≤δ) : Start a m := by
  intro n _ S hs hn
  exact start_sixth L hδ (by omega) ho h3 S (hs.prime13 ha) (fun _=>hm) hn

#print axioms start_of_extend
#print axioms start_no3_mixed
#print axioms start_ternary_mixed
end CyclePilotCoreEnvelope
