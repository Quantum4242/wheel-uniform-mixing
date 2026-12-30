import WheelTwiceOddPrimePower
import WheelSix

noncomputable section
namespace WheelTwiceOddTernary
open scoped BigOperators
open Finset WheelOddFamilies WheelTwiceOddPrimePower
set_option maxHeartbeats 1200000

def G (a:ZMod 3) : ZMod 5 := ([3,1,1]:List (ZMod 5))[a.val]!
def H (a:ZMod 3) : ZMod 5 := ([0,1,4]:List (ZMod 5))[a.val]!
private theorem reflect : ∀ a:ZMod 3,G (-a)=G a := by decide
private theorem injectiveG : ∀ a c:ZMod 3,G a=G c→c=a∨c= -a := by decide
private theorem injectiveH : Function.Injective H := by decide
private theorem fibreG : ∀ j:ZMod 3,∑ l:Fin 3,G (j+(l:ℕ) • (1:ZMod 3))=0 := by decide
private theorem fibreH : ∀ j:ZMod 3,∑ l:Fin 3,H (j+(l:ℕ) • (1:ZMod 3))=0 := by decide

theorem large (k:ℕ) (hk:2≤k) (B:ℝ) (hB:0≤B) :
    ∀ [NeZero (2*(3^k*3))],lateLaw (2*(3^k*3)) B := by
  classical
  intro inst
  let M:=3^k
  letI : NeZero M := ⟨by positivity⟩
  letI : NeZero (M*3) := ⟨by positivity⟩
  have hMo:Odd M := (by decide:Odd 3).pow
  have hM9:9≤M := by exact Nat.pow_le_pow_right (by decide:0<3) hk
  obtain ⟨b,hb⟩:=hMo
  have hMb:M=2*b+1 := by omega
  let L := if b%2=0 then b+1 else b+2
  have hLo:Odd L := by
    dsimp [L]
    split_ifs with h
    · exact ⟨b/2,by omega⟩
    · exact ⟨b/2+1,by omega⟩
  have hbL:b<L := by dsimp [L]; split_ifs <;> omega
  letI : NeZero L := ⟨by omega⟩
  have hsize:5*L<M*3-1 := by
    by_cases h:k=2
    · subst k
      have hM:M=9 := rfl
      have hh:b=4 := by omega
      simp [L,hh,hM]
    · have hM27:27≤M := by exact Nat.pow_le_pow_right (by decide:0<3) (by omega:3≤k)
      dsimp [L]; split_ifs <;> omega
  have hcov (r:ℕ) (hr:r.Prime) (hd:r∣M*3) : r∣3 :=
    hr.dvd_of_dvd_pow (by simpa [M,pow_succ] using hd : r∣3^(k+1))
  have hfG (r:ℕ) (hr:r.Prime) (hd:r∣3) (a:ZMod 3) :
      ∑ l:Fin r,G (a+(l:ℕ) • ((3/r:ℕ):ZMod 3))=0 := by
    have hh: r=3 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hd
    subst r; exact fibreG a
  have hfH (r:ℕ) (hr:r.Prime) (hd:r∣3) (a:ZMod 3) :
      ∑ l:Fin r,H (a+(l:ℕ) • ((3/r:ℕ):ZMod 3))=0 := by
    have hh: r=3 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hd
    subst r; exact fibreH a
  exact WheelTwiceOddResidue.residue_late (M:=M) (N:=3) (F:=ZMod 5) (C:=ZMod 3)
    (by decide) (by decide) (show Odd M from ⟨b,by omega⟩) (by omega) Nat.prime_three.squarefree
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) hcov
    G H reflect injectiveG injectiveH hfG hfH L b hMb hLo hbL (by rwa [ZMod.card])
    (by rw [ZMod.card]; decide) 1 (by decide) (charge_sound (p:=3) (k:=k) (by decide) (by decide)) B hB

/-- All twice-ternary wheels, including the two small certified boundaries. -/
theorem all_power (a:ℕ) (ha:0<a) (B:ℝ) (hB:0≤B) :
    ∀ [NeZero (2*3^a)],lateLaw (2*3^a) B := by
  intro inst
  cases a with
  | zero=>omega
  | succ a=>
    by_cases h:a=0
    · subst a; exact WheelSix.late B hB
    by_cases h':a=1
    · subst a; exact WheelEvenSeed18.late B hB
    simpa only [pow_succ] using large a (by omega) B hB

#print axioms all_power
end WheelTwiceOddTernary
