import WheelSquareSeedBuckets
import CyclePilotCorePackedRaw

namespace WheelRawLag
open scoped BigOperators
open Finset WheelSeedReadout WheelOddGridTrace CyclePilotCorePacked
variable {n s:ℕ} [NeZero n] [NeZero s]

def traceNat (s a b:ℕ) : ℤ :=
  if a=b then 1 else if a=(b+2*s)%(4*s) then -1 else 0

theorem trace_nat (a b:ZMod (4*s)) : trace (a-b)=traceNat s a.val b.val := by
  unfold trace traceNat
  have h0 : a-b=0 ↔ a.val=b.val := by rw [sub_eq_zero,(ZMod.val_injective (4*s)).eq_iff]
  have h2 : a-b=((2*s:ℕ):ZMod (4*s)) ↔ a.val=(b.val+2*s)%(4*s) := by
    rw [sub_eq_iff_eq_add,add_comm ((2*s:ℕ):ZMod (4*s))]
    rw [← (ZMod.val_injective (4*s)).eq_iff,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
  simp only [h0,h2]

def rawLag (n s:ℕ) (tag:ℕ→ℕ) (d:ℕ) : ℤ :=
  lsum n (fun j=>
    let k:=(j+d)%n
    (if j=0∨k=0 then 1 else (s:ℤ))*traceNat s (tag k) (tag j))

theorem lag_raw (f:ZMod n→ZMod (4*s)) (tag:ℕ→ℕ)
    (ht:∀ j:ZMod n,(vtag f j).val=tag j.val) (d:ZMod n) :
    lagInt f d=rawLag n s tag d.val := by
  unfold lagInt rawLag
  rw [←sum_zmod_raw n]
  apply sum_congr rfl
  intro j _
  have hj : j=0 ↔ j.val=0 := by rw [← (ZMod.val_injective n).eq_iff,ZMod.val_zero]
  have hk : j+d=0 ↔ (j.val+d.val)%n=0 := by
    rw [← (ZMod.val_injective n).eq_iff,ZMod.val_add,ZMod.val_zero]
  rw [trace_nat,ht,ht,ZMod.val_add]
  simp only [hj,hk]

#print axioms lag_raw
end WheelRawLag
