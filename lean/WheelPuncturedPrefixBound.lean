import CyclePilotCoreBudgetStep
import CyclePilotCorePrimeSchedule

noncomputable section
namespace WheelPuncturedPrefixBound
open CyclePilotCoreEnvelope CyclePilotCoreFiniteRetarget Finset

/-- The old ordinary prime-introduction proof yields a one-fifth margin
after adding thirteen to any base of order at least five that has
the one-third margin and the needed tenth moment. -/
theorem prefix13 {m:ℕ} [NeZero m] (hm:5≤m) (ho:Odd m) (hc:m.Coprime 13)
    (H:Budget m 3 (need m powers)) : HasMargin (m*13) (1/5) ∅ := by
  have hμ : exceptionMean 13 3 3 5=3 := by norm_num [exceptionMean]
  have V:=H.step (p:=13) (k:=1) (Q:=∅) (by omega) ho (Or.inr rfl) (by decide) (by decide) hc
      (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num; rw [hμ]; norm_num)
      (fun hd _=>by simp [need,hd,powers]) (by simp)
  norm_num at V
  rw [hμ] at V
  have hm' : (5:ℚ)≤m := by exact_mod_cast hm
  have hrec : nextReciprocal 13 m 3 3=3+4*(9+90/((m:ℚ)-1))/91 := by
    unfold nextReciprocal
    norm_num
  have hdiv : 90/((m:ℚ)-1)≤45/2 := by
    apply (div_le_iff₀ (by linarith:0<(m:ℚ)-1)).mpr
    linarith
  have hpos:0<nextReciprocal 13 m 3 3 := by
    rw [hrec]
    have he:0<90/((m:ℚ)-1):=div_pos (by norm_num) (by linarith)
    linarith
  have hle:nextReciprocal 13 m 3 3≤5 := by rw [hrec]; linarith
  exact V.weaken (ho.mul (by decide : Odd 13)) (by simp) hpos hle

#print axioms prefix13
end WheelPuncturedPrefixBound
