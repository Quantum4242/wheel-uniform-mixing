import WheelDyadicPackExists
import WheelDyadicPure
import CyclePilotDyadicPhysicalUAM
import CyclePilotDyadicMixedPhysicalUAM

noncomputable section
namespace WheelDyadicPackSources
open scoped BigOperators
open Finset WheelDyadicPackExists WheelDyadicPure

def cardSize (a m:ℕ) : ℕ := if m=1 then 2*2^a+1 else if a=0 then 3*m else if a=1 then 7*m else 3*m*(2^a+1)

theorem packed_prime {a h k card:ℕ} {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (P:CyclePilotDyadicPhysical.Pack a h k G H) (hp:Nat.Prime (2*h+1))
    (hG:Fintype.card G=card) (hH:Fintype.card H=card) (hgt:1<card) (ho:Odd card) :
    Nonempty (Packed (8*2^a*((2*h+1)^k*(2*h+1))) card) := by
  have ht:0<2^a := by positivity
  have hm:0<(2*h+1)^k*(2*h+1) := by positivity
  exact from_labels (t:=2*2^a*((2*h+1)^k*(2*h+1))) (by ring) (by nlinarith)
    ⟨2^a*((2*h+1)^k*(2*h+1)),by ring⟩ hG hH hgt ho
    (CyclePilotDyadicPhysical.label P) (CyclePilotDyadicPhysical.label_sound P hp)
    (CyclePilotDyadicPhysical.label_reflect P) (CyclePilotDyadicPhysical.label_sector P)
    (CyclePilotDyadicPhysical.label_zero_iff P) (CyclePilotDyadicPhysical.label_same_parity P)

theorem packed_mixed {a m card:ℕ} [NeZero m] {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (ho:Odd m) (P:CyclePilotDyadicMixedPhysical.Pack a m G H)
    (hG:Fintype.card G=card) (hH:Fintype.card H=card) (hgt:1<card) (hob:Odd card) :
    Nonempty (Packed (8*2^a*m) card) := by
  have ht:0<2^a := by positivity
  have hm:0<m := NeZero.pos _
  exact from_labels (t:=2*2^a*m) (by ring) (by nlinarith) ⟨2^a*m,by ring⟩ hG hH hgt hob
    (CyclePilotDyadicMixedPhysical.label ho P) (CyclePilotDyadicMixedPhysical.label_sound ho P)
    (CyclePilotDyadicMixedPhysical.label_reflect ho P) (CyclePilotDyadicMixedPhysical.label_sector ho P)
    (CyclePilotDyadicMixedPhysical.label_zero_iff ho P) (CyclePilotDyadicMixedPhysical.label_same_parity ho P)

theorem pure_core {b:ℕ} [NeZero (8*b)] (hb:0<b)
    (hp:∀ p:ℕ,Nat.Prime p→p∣8*b→p=2) : Nonempty (Packed (8*b) (2*b+1)) := by
  exact from_labels (t:=2*b) (by ring) (by omega) ⟨b,by ring⟩
    (G:=ZMod (2*b+1)) (H:=ZMod (2*b+1)) (ZMod.card _) (ZMod.card _) (by omega)
    ⟨b,rfl⟩ sector (sector_sound hp) refl
    (by intro i; by_cases h:i.val%2=0 <;> simp [sector,h]) sector_zero sep

#print axioms packed_prime
#print axioms packed_mixed
#print axioms pure_core
end WheelDyadicPackSources
