import WheelOnlySmallBaseRemains
import WheelPuncturedSeed15
import WheelPuncturedSeed21
import WheelPuncturedSeed35
import WheelPuncturedSeed175
import WheelPuncturedSeed45Packed
import WheelPuncturedSeed63Packed
import WheelPuncturedSeed75Packed
import WheelPuncturedSeed105Packed

noncomputable section
namespace WheelAllBaseBridge
open WheelPuncturedAllRouting WheelPuncturedLargePrime WheelPuncturedBaseRouting WheelOddFamilies CyclePilotRadical
theorem fromLaw {m:ℕ} [NeZero m] {J:Type} [Fintype J] {δ:ℝ}
  (L:WheelPuncturedLaw.Law m J δ) (hδ:0<δ) : HasPuncture m :=
  ⟨J,inferInstance,δ,hδ,⟨L⟩⟩
theorem all_base (h315:HasPuncture 315) (h525:HasPuncture 525) : BasePunctured := by
  intro b _ hb hb3 hmix
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact False.elim (hmix (by decide +kernel))
  · exact False.elim (hmix (by decide +kernel))
  · exact False.elim (hmix (by decide +kernel))
  · exact False.elim (hmix (by decide +kernel))
  · exact False.elim (hmix (by decide +kernel))
  · exact fromLaw WheelPuncturedSeed15.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed21.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed35.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed45.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed63.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed75.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed105.law (by norm_num)
  · exact fromLaw WheelPuncturedSeed175.law (by norm_num)
  · exact h315
  · exact h525
theorem all_late_iff (h315:HasPuncture 315) (h525:HasPuncture 525)
    {n:ℕ} [NeZero n] (hn:3≤n) (B:ℝ) (hB:0≤B) :
    lateLaw n B ↔ n≠4 := by
  constructor
  · intro h he
    subst n
    obtain ⟨J,hi,t,w,_,_,_,hw,hm,hu⟩:=h
    obtain ⟨i,j,hgap⟩:=WheelObstruction.wheel4_gap t w (fun k=>(hw k).le) hm
    rw [hu i j] at hgap
    norm_num at hgap
  · intro h
    exact WheelOnlySmallBaseRemains.all_positive (all_base h315 h525) hn h B hB
#print axioms all_base
#print axioms all_late_iff
end WheelAllBaseBridge
