import WheelPuncturedReduction
import CyclePilotCoreHasMargin

noncomputable section
namespace WheelPuncturedHighPrimeRoute
open WheelPuncturedLargePrime WheelPuncturedReduction CyclePilotCoreFiniteRetarget
open CyclePilotRadical

/-- The ordinary cycle margin is the only input required for all
small-excess odd cores containing a prime at least nineteen with
exponent one. The source theorem can be reused unchanged. -/
theorem from_large_factor
    (H:∀ (a:ℕ) [NeZero a],Odd a→3≤a→HasMargin a (1/9) ∅)
    {m p:ℕ} [NeZero m] (ho:Odd m) (hp:p.Prime) (h19:19≤p) (hd:p∣m)
    (hsq:¬p^2∣m) (ha:3≤m/p) : HasPuncture m := by
  obtain ⟨a,he⟩:=hd
  have hm : m=a*p := by rw [he,mul_comm]
  have hpos : 0<a := by
    have hx := NeZero.pos m
    rw [hm] at hx
    exact Nat.pos_of_ne_zero (fun hz=>by simp [hz] at hx)
  letI : NeZero a := ⟨hpos.ne'⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (2*a) := ⟨Nat.mul_ne_zero (by decide) hpos.ne'⟩
  letI : NeZero (a*p) := ⟨Nat.mul_ne_zero hpos.ne' hp.ne_zero⟩
  letI : NeZero (2*(a*p)) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne (a*p))⟩
  have ha3 : 3≤a := by rw [hm,Nat.mul_div_cancel a hp.pos] at ha; exact ha
  have hoa : Odd a := (Nat.odd_mul.mp (hm ▸ ho)).1
  have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
    intro hd'
    apply hsq
    rw [hm,pow_two]
    exact mul_dvd_mul hd' (dvd_refl p))).symm
  obtain ⟨k,⟨L⟩⟩:=H a hoa ha3
  exact (HasPuncture_congr hm).mpr (largePrimeLaw L ha3 hoa hp h19 hc)

/-- Divide out large repeated exponents once, then use a squarefree
high-prime factor; the coprimality requirement is automatic. -/
theorem radical_high_factor
    (H:∀ (a:ℕ) [NeZero a],Odd a→3≤a→HasMargin a (1/9) ∅)
    {m p:ℕ} [NeZero m] (ho:Odd m) (hm:1<m) (he:7≤excess m)
    (hp:p.Prime) (h19:19≤p) (hd:p∣m) (ha:3≤radical m/p) :
    HasPuncture m := by
  apply of_radical ho hm he
  have hR := radical_squarefree m
  have hpr : p∣radical m := radical_prime_cover (NeZero.ne m) hp hd
  have hsq : ¬p^2∣radical m := by
    rw [pow_two]
    exact Nat.squarefree_iff_prime_squarefree.mp hR p hp
  exact from_large_factor H (radical_odd ho) hp h19 hpr hsq ha

#print axioms from_large_factor
#print axioms radical_high_factor
end WheelPuncturedHighPrimeRoute
