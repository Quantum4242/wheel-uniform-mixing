import CyclePilotCoreConstant
import CyclePilotCoreSeed6C15
import CyclePilotCoreSeed6C21
import CyclePilotCoreSeed6C45
import CyclePilotCoreSeed6C63
import CyclePilotCoreSeed6C75
import CyclePilotCoreSeed6C105
import CyclePilotCoreSeed6C165
import CyclePilotCoreSeed6C195
import CyclePilotCoreSeed6C315
import CyclePilotCoreSeed6C525
import CyclePilotCoreSeedQ11C21
import CyclePilotCoreSeedQ11C45
import CyclePilotCoreSeedQ11C63
import CyclePilotCoreSeedQ11C75
import CyclePilotCoreSeedQ11C105
import CyclePilotCoreSeedQ11C315
import CyclePilotCoreSeedQ11C525
import CyclePilotCoreSeedQ13C21

/-! The same finite-set induction handles all small cores and the
exceptional excesses 3 and 5. No new numerical phase certificates. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget CyclePilotCoreMargin
variable {m : ℕ} [NeZero m] {J : Type} [Fintype J] {δ : ℝ}

def Seed (m : ℕ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : Finset ℕ), Fresh 11 m S → n=m*∏ p∈S,p → Budget n 9 ∅

private theorem prepared (A : CoreMarginLaw m J δ 6) (ho : Odd m) (hd : 1/3≤δ) :
    Budget m 3 powers :=
  (HasMargin.ofLaw (ofCore A powers (by decide))).retarget ho powers_ne _
    (by norm_num) (by norm_num; exact hd)

private theorem seed (A : CoreMarginLaw m J δ 6) (hm : 15≤m) (ho : Odd m)
    (hd : 3∣m) (hδ : 1/3≤δ) (h11 : Budget (m*11) 3 powers)
    (h13 : m<33 → Budget (m*13) 3 powers) : Seed m := by
  intro n _ S hs hn
  by_cases mem : 11∈S
  · exact finish13 (by omega) (ho.mul (by decide : Odd 11)) (by simpa [need,dvd_mul_of_dvd_left hd] using h11) _
      (hs.remove mem (fun q hq=>(hs q hq).2.1) (by decide)) (split_product hn mem)
  have ht : Fresh 13 m S := by
    intro p hp
    obtain ⟨pp,hle,hc⟩ := hs p hp
    exact ⟨pp,Gap.next (a:=11) (by decide) pp (by by_contra! h; exact mem ((show p=11 by omega) ▸ hp)),hc⟩
  by_cases h : 13∈S ∧ m<33
  · exact finish13 (by omega) (ho.mul (by decide : Odd 13)) (by simpa [need,dvd_mul_of_dvd_left hd] using h13 h.2) _
      (ht.remove h.1 (fun q hq=>(ht q hq).2.1) (by decide)) (split_product hn h.1)
  exact start_sixth A hδ hm ho hd S ht (fun e=>le_of_not_gt (fun f=>h ⟨e,f⟩)) hn

theorem seed15 : Seed 15 :=
  seed seed6_15 (by decide) (by decide) (by decide) (by norm_num)
    (prepared seed6_165 (by decide) (by norm_num))
    (fun _=>prepared seed6_195 (by decide) (by norm_num))

theorem seed21 : Seed 21 :=
  seed seed6_21 (by decide) (by decide) (by decide) (by norm_num)
    (initial_grid (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seedQ11_21 (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_21 a i)) (by norm_num))
    (fun _=>initial_grid (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seedQ13_21 (fun a i=>root_order (twirlTag scalarCoeff tagsQ13_21 a i)) (by norm_num))

private theorem large_seed {I : Type} [Fintype I] (A : CoreMarginLaw m J δ 6)
    (B : CoreMarginLaw m I δ 11) (hr : ∀ a i,11 • Additive.ofMul (B.phase a i)=0)
    (h : 45≤m ∧ Odd m ∧ 3∣m ∧ m.Coprime 11)
    (hδ : 2/5≤δ ∨ (105≤m ∧ 17/50≤δ)) : Seed m := by
  obtain ⟨hm,ho,hd,hc⟩ := h
  exact seed A (by omega) ho hd (by rcases hδ with h|h <;> linarith)
    (initial_grid (by omega) ho hd (by decide) (by decide) hc B hr hδ) (by omega)

theorem seeds : Seed 45 ∧ Seed 63 ∧ Seed 75 ∧ Seed 105 ∧ Seed 315 ∧ Seed 525 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact large_seed seed6_45 seedQ11_45
      (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_45 a i)) (by decide) (by norm_num)
  · exact large_seed seed6_63 seedQ11_63
      (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_63 a i)) (by decide) (by norm_num)
  · exact large_seed seed6_75 seedQ11_75
      (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_75 a i)) (by decide) (by norm_num)
  · exact large_seed seed6_105 seedQ11_105
      (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_105 a i)) (by decide) (by norm_num)
  · exact large_seed seed6_315 seedQ11_315
      (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_315 a i)) (by decide) (by norm_num)
  · exact large_seed seed6_525 seedQ11_525
      (fun a i=>root_order (twirlTag scalarCoeff tagsQ11_525 a i)) (by decide) (by norm_num)

#print axioms seed15
#print axioms seed21
#print axioms seeds
end CyclePilotCoreEnvelope
