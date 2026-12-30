import WheelFourfoldPack
import CyclePilotDyadicPhysicalUAM

noncomputable section
namespace WheelDyadicPack
open scoped BigOperators
open Finset WheelOddFamilies WheelFourfoldPack CyclePilotCharacterWindow CyclePilotCorrelation

/-- The fair zero-even sector branch directly reuses the cycle's sound
labels. Because the target groups are odd, its sharper wheel budget
follows from the older strict cycle budget. -/
theorem from_labels {n t:ℕ} [NeZero n] (hn:n=4*t) (ht:2≤t) (hte:Even t)
    {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (hG:1<Fintype.card G ∧ Fintype.card G<2*t-1) (hH:1<Fintype.card H ∧ Fintype.card H<2*t-1)
    (hGo:Odd (Fintype.card G)) (hHo:Odd (Fintype.card H))
    (f:ZMod n→G×H) (hs:sound lam f) (href:∀ i,f (-i)=f i)
    (hsec:∀ i,if i.val%2=0 then (f i).2=0 else (f i).1=0)
    (hz:∀ i,f i=0↔lam i=0) (hsep:∀ i j,i.val%2=j.val%2→f i=f j→lam i=lam j)
    (hns:¬IsSquare (n+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw n B0 := by
  subst n
  have hGb:Fintype.card G<2*t-2 := by obtain ⟨k,hk⟩:=hGo; have hh:=hG.2; omega
  have hHb:Fintype.card H<2*t-2 := by obtain ⟨k,hk⟩:=hHo; have hh:=hH.2; omega
  exact from_tags ht (fun ho=>False.elim ((Nat.not_odd_iff_even.mpr hte) ho)) hG.1 hH.1 hGb hHb hGo hHo f hs href hsec hz hsep hns B0 hB0

open CyclePilotDyadicPhysical CyclePilotFourfoldPowerTags
variable {a h k:ℕ}
local notation "tt" => (2^a)
local notation "p" => (2*h+1)
local notation "mp" => (p^k*p)
local notation "N" => (8*tt*mp)
local notation "L" => (4*tt*mp)

theorem packed {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (B:Pack a h k G H) (hp:Nat.Prime p)
    (hG:1<Fintype.card G ∧ Fintype.card G<L-1) (hH:1<Fintype.card H ∧ Fintype.card H<L-1)
    (hGo:Odd (Fintype.card G)) (hHo:Odd (Fintype.card H))
    (hns:¬IsSquare (N+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw N B0 := by
  have ht : 0<tt := by positivity
  have hm : 0<mp := by positivity
  exact from_labels (n:=N) (t:=2*tt*mp) (by ring) (by nlinarith) ⟨tt*mp,by ring⟩
    (by simpa only [show 2*(2*tt*mp)=L by ring] using hG) (by simpa only [show 2*(2*tt*mp)=L by ring] using hH) hGo hHo
    (label B) (label_sound B hp) (label_reflect B) (label_sector B) (label_zero_iff B) (label_same_parity B) hns B0 hB0

#print axioms from_labels
#print axioms packed
end WheelDyadicPack
