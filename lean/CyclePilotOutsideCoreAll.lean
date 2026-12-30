import CyclePilotCycleStartFactor
import CyclePilotSmallExcessDouble
import CyclePilotRemainingStarts

/-! The two formerly outstanding odd-double branches, including all
exponents. The radical of a half-order outside the 15/21 core stays
outside the core, because it divides the original order. -/
noncomputable section
namespace CyclePilotCycleStartFactor
open CyclePilotRadical CyclePilotCoreEnvelope CyclePilotCoreFiniteRetarget
open CyclePilotSmallExcessDouble CyclePilotExcessGeometry

private theorem allStarts : Starts :=
  ⟨start3,start5,start7,start9,start25,start35,start175,
    fun p hp h11=>by
      letI : NeZero p := ⟨hp.ne_zero⟩
      intro n _ S hs hn
      exact start_large (m:=p) hp h11 (n:=n) S hs hn⟩

theorem margin_outside_core {m : ℕ} [NeZero m] (ho : Odd m)
    (hm : 3≤m) (hc : ¬(15∣m ∨ 21∣m)) : HasMargin m (1/9) ∅ := by
  by_cases h7 : 7≤excess m
  · have hr := radical_odd ho
    have hr3 : 3≤radical m := by
      have h1 := radical_gt_one (show 1<m by omega)
      obtain ⟨k,hk⟩ := hr
      omega
    have hrc : ¬(15∣radical m ∨ 21∣radical m) := fun h=>
      hc (h.imp (fun hd=>hd.trans (radical_dvd m)) (fun hd=>hd.trans (radical_dvd m)))
    have H := budget_outside_core allStarts hr hr3 hrc (Or.inl (radical_excess_one m))
    exact excess_radical (by omega) ho h7 (by norm_num) (by norm_num)
      (by simpa [Budget] using H)
  · have hex : SmallExcess m := by
      obtain ⟨k,hk⟩ := excess_odd ho
      unfold SmallExcess
      omega
    simpa [Budget] using budget_outside_core allStarts ho hm hc hex

theorem finiteUniform_double_outside_core {m : ℕ} [NeZero m]
    (ho : Odd m) (hm : 3≤m) (hc : ¬(15∣m ∨ 21∣m)) : residueLaw (2*m) :=
  (margin_outside_core ho hm hc).physical hm ho (by norm_num)

#print axioms margin_outside_core
#print axioms finiteUniform_double_outside_core
end CyclePilotCycleStartFactor
