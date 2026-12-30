import WheelSquareDyadicData
import WheelDyadicPure

noncomputable section
namespace WheelSquareDyadicPure
open scoped BigOperators
open Finset WheelOddFamilies WheelSquareDyadicData WheelDyadicPure CyclePilotCharacterWindow CyclePilotCorrelation

theorem pure_core {b:ℕ} [NeZero (8*b)] (hb:2≤b)
    (hp:∀ p:ℕ,Nat.Prime p→p∣8*b→p=2)
    (D:Case (8*b)) (B₀:ℝ) (hB₀:0≤B₀) : lateLaw (8*b) B₀ := by
  classical
  have hcard:Fintype.card (ZMod (2*b+1))=2*b+1 := ZMod.card _
  exact from_labels (n:=8*b) (t:=2*b) (by ring) (by omega) ⟨b,by ring⟩
    (G:=ZMod (2*b+1)) (H:=ZMod (2*b+1)) (by rw [hcard]; omega) rfl (by rw [hcard]; omega)
    (by rw [hcard]; exact ⟨b,rfl⟩)
    sector (sector_sound hp) refl (by intro i; by_cases h:i.val%2=0 <;> simp [sector,h]) sector_zero sep D B₀ hB₀

#print axioms pure_core
end WheelSquareDyadicPure
