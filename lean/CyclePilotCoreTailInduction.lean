import CyclePilotCoreGrowthBudget
import CyclePilotCorePrimeSet

namespace CyclePilotCoreEnvelope
open scoped BigOperators
open Finset CyclePilotUnifiedCoreBudget

def Acoef : ℚ := (34/15)*(691/690)
def Ccoef : ℚ := (136/3375)*(103/(103-1657/92))*(103/102)

/-- Finite budget invariant. The set of already introduced primes is
recorded exactly, so every new prime is charged once. -/
structure TailState (m₀ : ℚ) (S : Finset ℕ) (m ρ : ℚ) : Prop where
  start_large : 1155≤m₀
  order_large : m₀≤m
  lower : 15/2≤ρ
  cap : ρ≤9
  primes : ∀ p∈S,103≤p ∧ Nat.Prime p
  credit : 4/225-Acoef*(∑ p∈S,term p)-
    Ccoef*(1/(m₀-1)-1/(m-1)) ≤ 1/ρ^2

theorem tail_start (m : ℚ) (hm : 1155≤m) :
    TailState m ∅ m (15/2) := by
  constructor
  · exact hm
  · rfl
  · rfl
  · norm_num
  · simp
  · norm_num [Acoef,Ccoef]

theorem tail_step (m₀ m ρ μ : ℚ) (S : Finset ℕ) (L : TailState m₀ S m ρ)
    (p : ℕ) (hp : Nat.Prime p) (hp103 : 103≤p) (hnew : p∉S)
    (hμ : 0≤μ) (hμr : μ≤ρ+1/92) :
    TailState m₀ (insert p S) (m*p) (nextReciprocal p m ρ μ) := by
  classical
  let r := nextReciprocal (p:ℚ) m ρ μ
  have hpR : (103:ℚ)≤p := by exact_mod_cast hp103
  have hm : 1<m := by linarith [L.start_large,L.order_large]
  have hρ : 15/2≤ρ := L.lower
  have hρ9 : ρ≤9 := L.cap
  have hrl : ρ≤r := by
    have hf : 0≤(ρ+1)*(ρ*μ+((p:ℚ)-μ)*((p:ℚ)-ρ-1)/(m-1)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) hμ)
       (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)))
    dsimp [r,nextReciprocal]
    have hn := div_nonneg hf (mul_nonneg (show (0:ℚ)≤p by linarith) (show 0≤(p:ℚ)-μ-ρ by linarith))
    linarith
  have hL : (15:ℚ)/2≤r := hρ.trans hrl
  have hS : ∀ q∈insert p S,103≤q ∧ Nat.Prime q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h|h
    · subst q; exact ⟨hp103,hp⟩
    · exact L.primes q h
  have htail := tail_loss (p:ℚ) m ρ μ hpR hm hρ hρ9 hμ hμr
  have hgrow := core_growth_telescope m (p:ℚ) hm hpR
  have hcoeff : 0≤(136/3375:ℚ) := by norm_num
  have hg := mul_le_mul_of_nonneg_left hgrow hcoeff
  have he : (136/3375:ℚ)*((p:ℚ)/((m-1)*((p:ℚ)-1657/92))) =
      (136/3375)*(p:ℚ)/((m-1)*((p:ℚ)-1657/92)) := by ring
  rw [he] at hg
  have hpterm : Acoef*term p = ((34/15)*(691/690))/((p:ℚ)*((p:ℚ)-1657/92)) := by
    unfold Acoef term a
    ring
  have hloss : 1/ρ^2-1/r^2 ≤ Acoef*term p+Ccoef*(1/(m-1)-1/(m*p-1)) := by
    rw [hpterm]
    unfold Ccoef
    dsimp [r]
    nlinarith only [htail,hg]
  have hcredit := L.credit
  have hcredit' : 4/225-Acoef*(∑ q∈insert p S,term q)-
      Ccoef*(1/(m₀-1)-1/(m*p-1)) ≤ 1/r^2 := by
    rw [Finset.sum_insert hnew]
    nlinarith only [hcredit,hloss]
  have hm0 : 1155≤m₀ := L.start_large
  have hmp : m₀≤m*p := by nlinarith [mul_nonneg (show 0≤m by linarith) (show (0:ℚ)≤p-1 by linarith),L.order_large]
  have hmpp : 0<m*p-1 := by linarith
  have hA : 0≤Acoef := by norm_num [Acoef]
  have hC : 0≤Ccoef := by norm_num [Ccoef]
  have hs := selectedPrimeBound (insert p S) hS
  have hSbound := mul_le_mul_of_nonneg_left hs.le hA
  have hrecip : 1/(m₀-1)≤1/1154 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hgrowth : Ccoef*(1/(m₀-1)-1/(m*p-1))≤Ccoef*(1/1154) := by
    apply mul_le_mul_of_nonneg_left _ hC
    have he : 0≤1/(m*p-1) := div_nonneg (by norm_num) hmpp.le
    linarith
  have hbudget : Acoef*(47/20000)+Ccoef*(1/1154)<4/225-1/81 := by
    norm_num [Acoef,Ccoef]
  have hInv : 1/81<1/r^2 := by linarith only [hcredit',hSbound,hgrowth,hbudget]
  have hcap : r≤9 := by
    by_contra h
    have hr9 : 9≤r := by linarith
    have hr2 : 81≤r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr9) (show 0≤r+9 by linarith)]
    have h' : 1/r^2≤1/81 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr2
    linarith
  exact ⟨L.start_large,hmp,hL,hcap,hS,hcredit'⟩

#print axioms tail_start
#print axioms tail_step
end CyclePilotCoreEnvelope
