import WheelSquareDyadicData
import WheelSmallSquareCertificate

noncomputable section
namespace WheelDyadicPackExists
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies WheelSectorCriterion WheelFourfoldPack
open WheelCycleLift CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotPrimePowerPhysical
set_option maxHeartbeats 1500000

/-- The reusable spectral certificate independent of clock realization. -/
structure Packed (n card:ℕ) [NeZero n] where
  G : Type
  H : Type
  [gGroup : AddCommGroup G]
  [hGroup : AddCommGroup H]
  [gFinite : Fintype G]
  [hFinite : Fintype H]
  [gDec : DecidableEq G]
  [hDec : DecidableEq H]
  S : SectorPack (n:=n) (A:=G) (B:=H)
  evenZero : S.a.val%2=0
  gCard : Fintype.card G=card
  hCard : Fintype.card H=card
  gt : 1<card

attribute [instance] Packed.gGroup Packed.hGroup Packed.gFinite Packed.hFinite Packed.gDec Packed.hDec

theorem Packed.congr {n m card:ℕ} [NeZero n] [NeZero m] (h:n=m)
    (P:Nonempty (Packed n card)) : Nonempty (Packed m card) := by subst n; exact P

theorem from_labels {n t card:ℕ} [NeZero n] (hn:n=4*t) (ht:2≤t) (hte:Even t)
    {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (hG:Fintype.card G=card) (hH:Fintype.card H=card) (hgt:1<card) (ho:Odd card)
    (f:ZMod n→G×H) (hs:sound lam f) (href:∀ i,f (-i)=f i)
    (hsec:∀ i,if i.val%2=0 then (f i).2=0 else (f i).1=0)
    (hz:∀ i,f i=0↔lam i=0) (hsep:∀ i j,i.val%2=j.val%2→f i=f j→lam i=lam j) :
    Nonempty (Packed n card) := by
  subst n
  have hodd : Odd (Fintype.card (G×H)) := by rw [Fintype.card_prod,hG,hH]; exact ho.mul ho
  obtain ⟨one,hhalf⟩ := odd_card_half hodd (f 0)
  let a : ZMod (4*t) := (t:ℕ)
  have hav : a.val=t := ZMod.val_natCast_of_lt (by omega)
  have hanv : (-a).val=3*t := by
    rw [val_neg_reflect,hav]; simp [CyclePilotReduction.reflectExponent,show t≠0 by omega]; omega
  let S : SectorPack (n:=4*t) (A:=G) (B:=H) := {
    f := f
    one := one
    a := a
    ha := by intro h; rw [h,ZMod.val_zero] at hav; omega
    han := by intro h; rw [h,hanv] at hav; omega
    hap := by rw [hav,hanv]; omega
    hhalf := hhalf
    hinj := odd_card_double hodd
    hs := hs
    href := href
    hEven := fun i hi=>by simpa [hi] using hsec i
    hOdd := fun i hi=>by simpa [hi] using hsec i
    hzero := fun i=>by rw [hz,zero_iff]; simp [a]
    hsep := fun i j hp heq h=>heq (hsep i j hp h) }
  have hpa:S.a.val%2=0 := by change a.val%2=0; rw [hav]; exact Nat.even_iff.mp hte
  exact ⟨⟨G,H,S,hpa,hG,hH,hgt⟩⟩

theorem realize_small {n s card:ℕ} [NeZero n] (hn:9≤n)
    (hs:n+1=s^2) (he:Even n) (Z:WheelSmallSquareCertificate.Cert s card)
    (P:Nonempty (Packed n card)) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨m,hm⟩:=he
  have h:n=2*m := by omega
  clear hm
  subst n
  obtain ⟨D⟩:=P
  letI : NeZero s := ⟨by have := Z.hs; omega⟩
  have hq:q (2*m)=(s:ℝ) := by
    unfold q
    have hh:((2*m:ℕ):ℝ)+1=(s:ℝ)^2 := by exact_mod_cast hs
    rw [hh,Real.sqrt_sq (by positivity)]
  exact WheelSmallSquareCertificate.realize Z hn hs hq D.S D.evenZero
    (by rw [D.gCard]; exact D.gt) D.gCard D.hCard B hB

#print axioms from_labels
#print axioms realize_small
end WheelDyadicPackExists
