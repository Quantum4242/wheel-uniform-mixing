import CyclePilotFourfoldPrimeUAM

/-! Balanced digit coordinates for a rank in the (2*h+1)^k cube.
The complement of an ordinary base-(2*h+1) rank negates every centered
digit, and the coordinate group has exponent (2*h+1). -/
noncomputable section
namespace CyclePilotBalancedDigits
open scoped BigOperators
open Finset

def digits (h : ℕ) : (k : ℕ) → ℕ → (Fin k → ZMod (2*h+1))
  | 0, _ => Fin.elim0
  | k+1, r => Fin.cases (((r%(2*h+1):ℕ):ZMod (2*h+1)) - (h:ZMod (2*h+1)))
        (fun i => digits h k (r/(2*h+1)) i)


theorem digit_head (h k r : ℕ) :
    digits h (k+1) r 0 = ((r%(2*h+1):ℕ):ZMod (2*h+1))-((h:ℕ):ZMod (2*h+1)) := rfl

theorem digit_tail (h k r : ℕ) (i : Fin k) :
    digits h (k+1) r i.succ = digits h k (r/(2*h+1)) i := rfl

theorem digits_injective (h k : ℕ) {r s : ℕ}
    (hr : r<(2*h+1)^k) (hs : s<(2*h+1)^k) (he : digits h k r=digits h k s) : r=s := by
  induction k generalizing r s with
  | zero => simp at hr hs; omega
  | succ k ih =>
    have hp : 0<(2*h+1) := by omega
    have hd : r/(2*h+1)<(2*h+1)^k := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using hr)
    have hd' : s/(2*h+1)<(2*h+1)^k := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using hs)
    have hrem : r%(2*h+1)=s%(2*h+1) := by
      have hh := congrFun he 0
      rw [digit_head,digit_head,sub_left_inj] at hh
      have hh' := congrArg ZMod.val hh
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp),ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] at hh'
    have hquot : r/(2*h+1)=s/(2*h+1) := by
      apply ih hd hd'
      funext i
      exact congrFun he i.succ
    have hr' := Nat.mod_add_div r (2*h+1)
    have hs' := Nat.mod_add_div s (2*h+1)
    rw [hrem,hquot] at hr'
    exact hr'.symm.trans hs'

/-- Complemented rank splits into the complemented quotient and remainder. -/
theorem comp_split (p q r : ℕ) (hp : 0<p) (hq : 0<q) (hr : r<p*q) :
    (p*q-1-r)%p=p-1-r%p ∧ (p*q-1-r)/p=q-1-r/p := by
  have hrem := Nat.mod_lt r hp
  have hquot : r/p<q := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using hr)
  have hmul : p*(q-1-r/p)+p*(r/p)=p*(q-1) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have hmul' : p*(q-1)+p=p*q := by
    calc
      _ = p*(q-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤q)]
  have hr' := Nat.mod_add_div r p
  have hsplit : p*q-1-r = (p-1-r%p)+p*(q-1-r/p) := by
    omega
  rw [hsplit]
  constructor
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega),zero_add]

theorem digit_complement (h k : ℕ) (r : ℕ) (hr : r<(2*h+1)^k) :
    digits h k ((2*h+1)^k-1-r) = -digits h k r := by
  induction k generalizing r with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    have hp : 0<(2*h+1) := by omega
    have hq : 0<(2*h+1)^k := pow_pos hp _
    have hrr : r<(2*h+1)*(2*h+1)^k := by simpa [pow_succ,Nat.mul_comm] using hr
    obtain ⟨hm,hd⟩ := comp_split (2*h+1) ((2*h+1)^k) r hp hq hrr
    rw [← pow_succ'] at hm hd
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [digit_head,Pi.neg_apply,hm]
      have hh : ((2*h+1)-1-r%(2*h+1):ℕ)+r%(2*h+1) = 2*h := by have := Nat.mod_lt r hp; omega
      have hc := congrArg (fun n : ℕ => (n:ZMod (2*h+1))) hh
      rw [Nat.cast_add,Nat.cast_mul] at hc
      linear_combination hc
    · simp only [digit_tail,Pi.neg_apply,hd]
      have hdiv : r/(2*h+1)<(2*h+1)^k := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using hr)
      exact congrFun (ih _ hdiv) j

theorem digits_center_zero (h k : ℕ) :
    digits h k (((2*h+1)^k-1)/2)=0 := by
  have hp : 0<(2*h+1) := by omega
  have hodd : Odd ((2*h+1)^k) := (show Odd (2*h+1) from ⟨h,by ring⟩).pow
  have hpos : 0<(2*h+1)^k := pow_pos hp _
  have hc : ((2*h+1)^k-1)/2<(2*h+1)^k := by omega
  have hsym : (2*h+1)^k-1-((2*h+1)^k-1)/2=((2*h+1)^k-1)/2 := by
    obtain ⟨a,ha⟩ := hodd
    omega
  have he := digit_complement h k (((2*h+1)^k-1)/2) hc
  rw [hsym] at he
  funext i
  have hh := congrFun he i
  change digits h k (((2*h+1)^k-1)/2) i = -digits h k (((2*h+1)^k-1)/2) i at hh
  have hu : IsUnit (2:ZMod (2*h+1)) :=
    (ZMod.isUnit_iff_coprime 2 (2*h+1)).2 (show Odd (2*h+1) from ⟨h,by ring⟩).coprime_two_left
  obtain ⟨u,hu⟩ := hu
  have hx : (2:ZMod (2*h+1))*digits h k (((2*h+1)^k-1)/2) i=0 := by linear_combination hh
  rw [← hu] at hx
  have hz := congrArg (fun z : ZMod (2*h+1) => (↑u⁻¹:ZMod (2*h+1))*z) hx
  simpa [← mul_assoc] using hz

theorem digit_exponent (h k : ℕ) (f : Fin k → ZMod (2*h+1)) : (2*h+1) • f=0 := by
  funext i
  change (2*h+1) • f i=0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

#print axioms digits_injective
#print axioms comp_split
#print axioms digit_complement
#print axioms digits_center_zero
#print axioms digit_exponent
end CyclePilotBalancedDigits
