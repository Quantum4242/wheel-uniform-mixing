import WheelSquareEvenPacked
import WheelFourfoldPack
import CyclePilotDyadicPhysicalUAM
import CyclePilotDyadicMixedPhysicalUAM

noncomputable section
namespace WheelSquareDyadicPack
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies WheelSectorCriterion WheelFourfoldPack
open WheelCycleLift CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotPrimePowerPhysical
set_option maxHeartbeats 1200000

theorem from_pack_order {n m s l:ℕ} [NeZero n] [NeZero s]
    {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (hn:n=2*m) (he:s=2*l+3) (hl:31≤l) (hq:q n=(s:ℝ)) (hm:2002≤m)
    (S:SectorPack (n:=n) (A:=G) (B:=H)) (ha:S.a.val%2=0)
    (hG:1<Fintype.card G) (hGH:Fintype.card G=Fintype.card H)
    (hsize:16*Fintype.card G≤15*m) (B₀:ℝ) (hB₀:0≤B₀) : lateLaw n B₀ := by
  subst n
  exact WheelSquareEvenPacked.from_pack he hl hq hm S ha hG hGH hsize B₀ hB₀

/-- Square-clock counterpart of the nonsquare dyadic pack. The old
spectral label is unchanged; only its realization and size budget differ. -/
theorem from_labels {n t:ℕ} [NeZero n] (hn:n=4*t) (ht:2≤t) (hte:Even t)
    {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (hG:1<Fintype.card G) (hGH:Fintype.card G=Fintype.card H) (hsize:16*Fintype.card G≤15*(2*t))
    (hGo:Odd (Fintype.card G))
    (f:ZMod n→G×H) (hs:sound lam f) (href:∀ i,f (-i)=f i)
    (hsec:∀ i,if i.val%2=0 then (f i).2=0 else (f i).1=0)
    (hz:∀ i,f i=0↔lam i=0) (hsep:∀ i j,i.val%2=j.val%2→f i=f j→lam i=lam j)
    {s l:ℕ} [NeZero s] (he:s=2*l+3) (hl:31≤l) (hq:q n=(s:ℝ)) (hlarge:2002≤2*t)
    (B₀:ℝ) (hB₀:0≤B₀) : lateLaw n B₀ := by
  subst n
  have hodd : Odd (Fintype.card (G×H)) := by rw [Fintype.card_prod,← hGH]; exact hGo.mul hGo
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
  have h4 : 2*(2*t)=4*t := by ring
  have hpa:S.a.val%2=0 := by change a.val%2=0; rw [hav]; exact Nat.even_iff.mp hte
  exact from_pack_order h4.symm he hl hq hlarge S hpa hG hGH hsize B₀ hB₀

#print axioms from_labels
end WheelSquareDyadicPack
