import WheelPuncturedPrefixRouting
import CyclePilotCoreSeedFamily
import CyclePilotRemainingStarts

noncomputable section
namespace WheelPuncturedPrefixTables
open Finset CyclePilotCoreEnvelope CyclePilotCoreFiniteRetarget CyclePilotCoreMargin
open CyclePilotMixedStartGrid WheelPuncturedPrefixRouting WheelPuncturedBaseRouting WheelPuncturedAllRouting

theorem prepPrime {p:ℕ} [NeZero p] (hp:p.Prime) (ho:Odd p) (P:Finset ℤ)
    (hP:∀ k∈P,¬(p:ℤ)∣k) : Budget p 3 P :=
  (CyclePilotPrimeSeed.prime_hasMargin hp ho P hP).retarget ho
    (fun k hk hz=>hP k hk (hz.symm ▸ dvd_zero _)) _ (by norm_num) (by norm_num)

theorem prep6 {m:ℕ} [NeZero m] {J:Type} [Fintype J] {δ:ℝ}
    (A:CoreMarginLaw m J δ 6) (ho:Odd m) (hδ:1/3≤δ) : Budget m 3 powers :=
  (HasMargin.ofLaw (ofCore A powers (by decide))).retarget ho powers_ne _
    (by norm_num) (by norm_num;exact hδ)

theorem base3 : Base3 := by
  intro b _ hb hb3
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · simpa [need,powers] using prepPrime (p:=3) (by decide) (by decide) powers (by decide)
  · simpa [need,powers] using prepPrime (p:=5) (by decide) (by decide) ∅ (by decide)
  · simpa [need,powers] using prepPrime (p:=7) (by decide) (by decide) ∅ (by decide)
  · simpa [Budget,need,powers] using CyclePilotPrimeSeed.margin9 powers (by decide)
  · simpa [Budget,need] using margin25
  · simpa [need] using prep6 seed6_15 (by decide) (by norm_num)
  · simpa [need] using prep6 seed6_21 (by decide) (by norm_num)
  · simpa [Budget,need] using margin35
  · simpa [need] using prep6 seed6_45 (by decide) (by norm_num)
  · simpa [need] using prep6 seed6_63 (by decide) (by norm_num)
  · simpa [need] using prep6 seed6_75 (by decide) (by norm_num)
  · simpa [need] using prep6 seed6_105 (by decide) (by norm_num)
  · simpa [Budget,need] using margin175
  · simpa [need] using prep6 seed6_315 (by decide) (by norm_num)
  · simpa [need] using prep6 seed6_525 (by decide) (by norm_num)
theorem base11 : Base11 := by
  intro b _ hb hb3
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · simpa [Budget,need,powers] using margin33
  · simpa [Budget,need,powers] using margin55
  · simpa [Budget,need,powers] using margin77
  · simpa [Budget,need,powers] using margin99
  · simpa [Budget,need] using initial_grid_empty (m:=25) (p:=11) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (ofCore seed25 ∅ (by simp)) seed25_root (by norm_num)
  · simpa [need] using prep6 seed6_165 (by decide) (by norm_num)
  · simpa [need] using initial_grid (m:=21) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_21 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_21 a i)) (by norm_num)
  · simpa [Budget,need] using initial_grid_empty (m:=35) (p:=11) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (ofCore seed35 ∅ (by simp)) seed35_root (by norm_num)
  · simpa [need] using initial_grid (m:=45) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_45 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_45 a i)) (by norm_num)
  · simpa [need] using initial_grid (m:=63) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_63 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_63 a i)) (by norm_num)
  · simpa [need] using initial_grid (m:=75) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_75 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_75 a i)) (by norm_num)
  · simpa [need] using initial_grid (m:=105) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_105 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_105 a i)) (by norm_num)
  · simpa [Budget,need] using initial_grid_empty (m:=175) (p:=11) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (ofCore seed175 ∅ (by simp)) seed175_root (by norm_num)
  · simpa [need] using initial_grid (m:=315) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_315 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_315 a i)) (by norm_num)
  · simpa [need] using initial_grid (m:=525) (p:=11) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) seedQ11_525 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_525 a i)) (by norm_num)

theorem prefix5 : Prefix5 := by
  apply prefix_all base3 base11
  · exact prepPrime (p:=11) (by decide) (by decide) ∅ (by simp)
  · exact prepPrime (p:=13) (by decide) (by decide) ∅ (by simp)
  · exact (HasMargin.thin margin39 ∅ (empty_subset _)).retarget (by decide) (by simp) _ (by norm_num) (by norm_num)

#print axioms base3
#print axioms base11
#print axioms prefix5
end WheelPuncturedPrefixTables
