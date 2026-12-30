import CyclePilotCorePrimeArithmetic
import CyclePilotCoreEnvelopeBridge

/-! Carry the certified physical law through the rational budget calculation.
The input and output lists of moments may differ. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open CyclePilotCoreFiniteRetarget CyclePilotCorePrimeStep
variable {m p k : ℕ} [NeZero m] [NeZero p] {ρ τ : ℚ} {P Q : Finset ℤ}

def Budget (m : ℕ) [NeZero m] (ρ : ℚ) (P : Finset ℤ) : Prop :=
  HasMargin m (1/(ρ:ℝ)) P

theorem Budget.weaken (H : Budget m ρ P) (ho : Odd m) (hp : ∀ l∈P,l≠0)
    (hr : 0<ρ) (hle : ρ≤τ) : Budget m τ P := by
  have h₁ : (0:ℝ)<ρ := by exact_mod_cast hr
  have h₂ : (ρ:ℝ)≤τ := by exact_mod_cast hle
  exact HasMargin.retarget H ho hp _ (div_nonneg zero_le_one (h₁.le.trans h₂))
    (one_div_le_one_div_of_le h₁ h₂)

theorem Budget.step (H : Budget m ρ P) (hm : 1<m) (ho : Odd m) (h3 : 3∣m ∨ Q=∅)
    (hp : p.Prime) (hp11 : 11≤p) (hc : m.Coprime p)
    (hk : 1≤k) (hkp : 2*k+3<p) (hl : 2*(k:ℚ)+1≤ρ) (hu : ρ≤2*(k:ℚ)+3)
    (hg : 0<(p:ℚ)-exceptionMean p ρ (2*k+1) (2*k+3)-ρ)
    (hin : 3∣m → k=1 → (p:ℤ)-3∈P) (hout : ∀ l∈Q,¬(p:ℤ)∣l) :
    Budget (m*p) (nextReciprocal p m ρ (exceptionMean p ρ (2*k+1) (2*k+3))) Q := by
  obtain ⟨h,rfl⟩ := hp.odd_of_ne_two (by omega)
  let : Fact (Nat.Prime (2*h+1)) := ⟨hp⟩
  have ht : (ρ:ℝ)<(2*h+1:ℝ)-((ρ:ℝ)*(2*h+1)-(2*k+1)*(2*k+3))/
      ((2*h+1)-(2*k+1)-(2*k+3)+ρ) := by
    have hq := sub_pos.mp hg
    unfold exceptionMean at hq
    push_cast at hq
    exact_mod_cast hq
  have hpow : 3∣m → k=1 → ((2*(h-k):ℕ):ℤ)∈P := by
    intro hd he
    rw [show ((2*(h-k):ℕ):ℤ)=((2*h+1:ℕ):ℤ)-3 by omega]
    exact hin hd he
  obtain ⟨n,⟨A⟩⟩ := H
  have B := adjacent_step h k hm ho h3 hc hk (by omega) ρ
    (by exact_mod_cast hl) (by exact_mod_cast hu) ht
    (P:=Q) (fun l hL he=>hout l hL (he.symm ▸ dvd_zero _)) A hpow hp11 hout
  have hρ : 0<ρ := by linarith [show (0:ℚ)≤k by positivity]
  have eq := actual_margin_reciprocal _ (m:ℚ) _ _ (by exact_mod_cast hp.one_lt)
    (by exact_mod_cast hm) hρ hg
  unfold Budget
  rw [← eq]
  dsimp only [exceptionMean] at *
  push_cast
  exact B

#print axioms Budget.weaken
#print axioms Budget.step
end CyclePilotCoreEnvelope
