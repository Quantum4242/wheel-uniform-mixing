import WheelSquareDyadicAll

noncomputable section
namespace WheelSquareDyadicClosed
open WheelOddFamilies WheelSquareDyadicData

theorem large_square {n s:ℕ} [NeZero n]
    (hs:n+1=s^2) (ho:Odd s) (h65:65≤s)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  have hmod : s^2%8=1 := by
    rw [pow_two,Nat.mul_mod]
    have hb:s%8<8 := Nat.mod_lt _ (by decide)
    have hh:(s%8)%2=1 := (Nat.mod_mod_of_dvd s (by decide:2∣8)).trans (Nat.odd_iff.mp ho)
    interval_cases (s%8) <;> norm_num <;> omega
  have hd:8∣n := by
    rw [← hs] at hmod
    exact Nat.dvd_of_mod_eq_zero (by omega)
  exact WheelSquareDyadicAll.all_square hd (of_square hs ho h65) B hB

#print axioms large_square
end WheelSquareDyadicClosed
