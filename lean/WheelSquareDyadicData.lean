import WheelSquareDyadicPack

noncomputable section
namespace WheelSquareDyadicData
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies CyclePilotCharacterWindow CyclePilotCorrelation

/-- Large square order as a compact transportable hypothesis. -/
def Case (n:ℕ) : Prop := ∃ s l:ℕ, s=2*l+3 ∧ 31≤l ∧ q n=(s:ℝ) ∧ 4004≤n

theorem Case.congr {n m:ℕ} (h:n=m) (v:Case n) : Case m := h ▸ v

theorem of_square {n s:ℕ} (hs:n+1=s^2) (ho:Odd s) (h65:65≤s) : Case n := by
  obtain ⟨l,hl⟩:=ho
  refine ⟨s,l-1,by omega,by omega,?_,?_⟩
  · unfold q
    have hh : (n:ℝ)+1=(s:ℝ)^2 := by exact_mod_cast hs
    rw [hh,Real.sqrt_sq (by positivity)]
  · nlinarith

theorem from_labels {n t:ℕ} [NeZero n] (hn:n=4*t) (ht:2≤t) (hte:Even t)
    {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (hG:1<Fintype.card G) (hGH:Fintype.card G=Fintype.card H) (hsize:16*Fintype.card G≤15*(2*t)) (hGo:Odd (Fintype.card G))
    (f:ZMod n→G×H) (hs:sound lam f) (href:∀ i,f (-i)=f i)
    (hsec:∀ i,if i.val%2=0 then (f i).2=0 else (f i).1=0)
    (hz:∀ i,f i=0↔lam i=0) (hsep:∀ i j,i.val%2=j.val%2→f i=f j→lam i=lam j)
    (D:Case n) (B₀:ℝ) (hB₀:0≤B₀) : lateLaw n B₀ := by
  obtain ⟨s,l,he,hl,hq,hN⟩ := D
  have hlarge:2002≤2*t := by omega
  letI : NeZero s := ⟨by omega⟩
  exact WheelSquareDyadicPack.from_labels hn ht hte hG hGH hsize hGo f hs href hsec hz hsep he hl hq hlarge B₀ hB₀

end WheelSquareDyadicData
namespace WheelSquareDyadicData
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies CyclePilotCharacterWindow CyclePilotCorrelation

theorem packed_prime {a h k:ℕ} {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (P:CyclePilotDyadicPhysical.Pack a h k G H) (hp:Nat.Prime (2*h+1))
    (hG:1<Fintype.card G) (hGH:Fintype.card G=Fintype.card H)
    (hsize:16*Fintype.card G≤15*(4*2^a*((2*h+1)^k*(2*h+1))))
    (hGo:Odd (Fintype.card G)) (D:Case (8*2^a*((2*h+1)^k*(2*h+1))))
    (B₀:ℝ) (hB₀:0≤B₀) :
    lateLaw (8*2^a*((2*h+1)^k*(2*h+1))) B₀ := by
  have ht:0<2^a := by positivity
  have hm:0<(2*h+1)^k*(2*h+1) := by positivity
  apply from_labels (t:=2*2^a*((2*h+1)^k*(2*h+1))) (by ring) (by nlinarith) 
    ⟨2^a*((2*h+1)^k*(2*h+1)),by ring⟩ hG hGH _ hGo
    (CyclePilotDyadicPhysical.label P) (CyclePilotDyadicPhysical.label_sound P hp)
    (CyclePilotDyadicPhysical.label_reflect P) (CyclePilotDyadicPhysical.label_sector P)
    (CyclePilotDyadicPhysical.label_zero_iff P) (CyclePilotDyadicPhysical.label_same_parity P) D B₀ hB₀
  convert hsize using 1 <;> ring

theorem packed_mixed {a m:ℕ} [NeZero m] {G H:Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (ho:Odd m) (P:CyclePilotDyadicMixedPhysical.Pack a m G H)
    (hG:1<Fintype.card G) (hGH:Fintype.card G=Fintype.card H)
    (hsize:16*Fintype.card G≤15*(4*2^a*m))
    (hGo:Odd (Fintype.card G)) (D:Case (8*2^a*m)) (B₀:ℝ) (hB₀:0≤B₀) :
    lateLaw (8*2^a*m) B₀ := by
  have ht:0<2^a := by positivity
  have hm:0<m := NeZero.pos _
  apply from_labels (t:=2*2^a*m) (by ring) (by nlinarith) ⟨2^a*m,by ring⟩ hG hGH _ hGo
    (CyclePilotDyadicMixedPhysical.label ho P) (CyclePilotDyadicMixedPhysical.label_sound ho P)
    (CyclePilotDyadicMixedPhysical.label_reflect ho P) (CyclePilotDyadicMixedPhysical.label_sector ho P)
    (CyclePilotDyadicMixedPhysical.label_zero_iff ho P) (CyclePilotDyadicMixedPhysical.label_same_parity ho P) D B₀ hB₀
  convert hsize using 1 <;> ring
end WheelSquareDyadicData
