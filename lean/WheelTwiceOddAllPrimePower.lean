import WheelTwiceOddTernary
import WheelTwiceOddPrime

noncomputable section
namespace WheelTwiceOddAllPrimePower
open WheelOddFamilies

theorem all (p a:ℕ) (hp:p.Prime) (ho:Odd p) (ha:0<a)
    (B:ℝ) (hB:0≤B) : ∀ [NeZero (2*p^a)],lateLaw (2*p^a) B := by
  intro inst
  by_cases h:p=3
  · subst p; exact WheelTwiceOddTernary.all_power a ha B hB
  have hp5:5≤p := by have := hp.two_le; obtain ⟨k,hk⟩:=ho; omega
  cases a with
  | zero=>omega
  | succ k=>
    by_cases hk:k=0
    · subst k
      obtain ⟨h,hh⟩:=ho
      subst p
      simpa using WheelTwiceOddPrime.late hp hp5 B hB
    · letI : NeZero (2*(p^k*p)) := ⟨by have := hp.pos; positivity⟩
      simpa only [pow_succ] using WheelTwiceOddPrimePower.large hp hp5 (Nat.pos_of_ne_zero hk) B hB

#print axioms all
end WheelTwiceOddAllPrimePower
