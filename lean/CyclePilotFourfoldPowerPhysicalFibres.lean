import CyclePilotFourfoldSectorTags

/-! Reindexing the physical odd-prime fibres by the CRT multiplier four,
and the exact zero tag in the sine sector. -/
noncomputable section
namespace CyclePilotFourfoldPowerTags
open scoped BigOperators
open Finset CyclePilotBalancedDigits CyclePilotCenteredRank CyclePilotFourfoldTopDigit

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)

theorem sineTag_zero : sineTag (0:ZMod m)=0 := by
  have he := sineTag_reflect (0:ZMod m)
  rw [neg_zero] at he
  have hu : IsUnit (2:ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).2 (show Odd p from ⟨h,by ring⟩).coprime_two_left
  obtain ⟨u,hu⟩ := hu
  have hcancel (x : ZMod p) (hx : x=-x) : x=0 := by
    have hh : (2:ZMod p)*x=0 := by linear_combination hx
    rw [← hu] at hh
    have hg := congrArg (fun z : ZMod p => (↑u⁻¹:ZMod p)*z) hh
    simpa [← mul_assoc] using hg
  apply Prod.ext
  · funext i
    apply hcancel
    exact congrFun (congrArg Prod.fst he) i
  · exact hcancel _ (congrArg Prod.snd he)

theorem sineTag_zero_iff (c : ZMod m) : sineTag c=0 ↔ c=0 := by
  constructor
  · intro hh
    apply sineTag_injective
    rw [hh,sineTag_zero]
  · rintro rfl
    exact sineTag_zero

theorem fibre_four_reindex (hp : Nat.Prime p)
    {B : Type*} [AddCommMonoid B] (F : ZMod m→B) (c : ZMod m) :
    ∑ l : Fin p,F (c+((4*q*l.val:ℕ):ZMod m)) =
      ∑ l : Fin p,F (c+((q*l.val:ℕ):ZMod m)) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hf : (4:ZMod p)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp (by exact_mod_cast he)
    have hle := Nat.le_of_dvd (by decide : 0<4) hd
    have hne : p≠4 := by omega
    have hpodd : p%2=1 := by omega
    have h3 : p=3 := by omega
    rw [h3] at hd
    omega
  let E : ZMod p ≃ ZMod p := Equiv.ofBijective (fun z => (4:ZMod p)*z)
    ⟨fun a b he => mul_left_cancel₀ hf he,
     Finite.injective_iff_surjective.mp (fun a b he => mul_left_cancel₀ hf he)⟩
  let e : Fin p ≃ Fin p := (ZMod.finEquiv p).toEquiv.trans (E.trans (ZMod.finEquiv p).toEquiv.symm)
  have he (l : Fin p) : (e l).val=(4*l.val)%p := by
    have hv : (ZMod.finEquiv p l : ZMod p)=(l.val:ℕ) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p l)]
      rfl
    have hv' : (ZMod.finEquiv p (e l) : ZMod p)=((e l).val:ℕ) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p (e l))]
      rfl
    have heq : (ZMod.finEquiv p (e l) : ZMod p)=4*(ZMod.finEquiv p l) := by
      simp [e,E]
      rfl
    rw [hv,hv'] at heq
    have hh := congrArg ZMod.val heq
    change (((e l).val:ℕ):ZMod p).val=(((4:ℕ):ZMod p)*(l.val:ZMod p)).val at hh
    rw [ZMod.val_natCast_of_lt (e l).isLt,← Nat.cast_mul,ZMod.val_natCast] at hh
    exact hh
  apply Fintype.sum_equiv e
  intro l
  congr 1
  rw [he]
  have hh := Nat.mod_add_div (4*l.val) p
  have hprod : 4*q*l.val=q*((4*l.val)%p)+m*((4*l.val)/p) := by
    calc
      _ = q*(4*l.val) := by ring
      _ = q*((4*l.val)%p+p*((4*l.val)/p)) := congrArg (fun z => q*z) hh.symm
      _ = _ := by ring
  rw [hprod,Nat.cast_add,Nat.cast_mul (q*p),ZMod.natCast_self,zero_mul,add_zero]

theorem odd_prime_divisor (hp : Nat.Prime p) (r : ℕ) (hr : Nat.Prime r) (hd : r∣m) : r=p := by
  rw [← pow_succ] at hd
  exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)

theorem sineTag_physical_fibre (hp : Nat.Prime p) (r : ℕ) (hr : Nat.Prime r)
    (hd : r∣m) (c : ZMod m) :
    ∑ l : Fin r,sineTag (c+((4*(m/r)*l.val:ℕ):ZMod m))=0 := by
  have he := odd_prime_divisor hp r hr hd
  subst r
  rw [show m/p=q by exact Nat.mul_div_cancel q p_pos,fibre_four_reindex hp]
  exact sineTag_fibre_sum c

theorem cosineTag_physical_fibre (hp : Nat.Prime p) (r : ℕ) (hr : Nat.Prime r)
    (hd : r∣m) (c : ZMod m) :
    ∑ l : Fin r,cosineTag (c+((4*(m/r)*l.val:ℕ):ZMod m))=0 := by
  have he := odd_prime_divisor hp r hr hd
  subst r
  rw [show m/p=q by exact Nat.mul_div_cancel q p_pos,fibre_four_reindex hp]
  exact cosineTag_fibre_sum (by have := hp.two_le; omega) c

#print axioms sineTag_zero_iff
#print axioms fibre_four_reindex
#print axioms sineTag_physical_fibre
#print axioms cosineTag_physical_fibre
end CyclePilotFourfoldPowerTags
