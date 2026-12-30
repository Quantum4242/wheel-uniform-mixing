import WheelSquareDyadicClosed
import WheelSmallSquareClosed
import WheelEightClosed
import WheelSquareEvenSeed24
import WheelSquareEvenSeed48
import WheelSquareEvenSeed80
import WheelSquareEvenSeed120Fast
import WheelSquareEvenSeed168Packed
import WheelSquareEvenSeed224Packed
import WheelSquareEvenSeed288Final

noncomputable section
namespace WheelAllSquareEven
open WheelOddFamilies

theorem all (n s:ℕ) [NeZero n] (hn:3≤n) (hs:n+1=s^2) (ho:Odd s)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases h65:65≤s
  · exact WheelSquareDyadicClosed.large_square hs ho h65 B hB
  by_cases h19:19≤s
  · exact WheelSmallSquareClosed.all hs ho h19 (by obtain ⟨k,hk⟩:=ho; omega) B hB
  have h3:3≤s := by
    by_contra! h
    have hs1:s=1 := by obtain ⟨k,hk⟩:=ho; omega
    rw [hs1] at hs
    norm_num at hs
    omega
  have he : s=3 ∨ s=5 ∨ s=7 ∨ s=9 ∨ s=11 ∨ s=13 ∨ s=15 ∨ s=17 := by
    obtain ⟨k,hk⟩:=ho
    omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h:n=8 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelEightClosed.late B hB)
  · have h:n=24 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed24.late B hB)
  · have h:n=48 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed48.late B hB)
  · have h:n=80 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed80.late B hB)
  · have h:n=120 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed120.late B hB)
  · have h:n=168 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed168Packed.late B hB)
  · have h:n=224 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed224Packed.late B hB)
  · have h:n=288 := by norm_num at hs; omega
    exact (lateLaw_congr h B).mpr (WheelSquareEvenSeed288Packed.late B hB)

#print axioms all
end WheelAllSquareEven
