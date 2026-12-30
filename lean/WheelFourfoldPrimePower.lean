import WheelFourfoldPack
import CyclePilotFourfoldSectorUAM
import WheelEvenSeed12
import WheelEvenSeed20

noncomputable section
namespace WheelFourfoldPrimePower
open scoped BigOperators
open Finset WheelOddFamilies WheelFourfoldPack CyclePilotFourfoldCosine CyclePilotFourfoldPrimeLabels

/-- Every odd prime rim core p≥7. Uses the existing certified CRT labels,
with the sharper wheel cardinal budget (rather than cycle mixing itself). -/
theorem prime_large (h:ℕ) (hp:Nat.Prime (2*h+1)) (h7:7≤2*h+1) (B0:ℝ) (hB0:0≤B0) : lateLaw (4*(2*h+1)) B0 := by
  let p := 2*h+1
  let K := topSize h
  have hh : 3≤h := by omega
  have h6 : h%2=0 → 6≤h := by
    intro he
    by_contra! hlt
    have h4:h=4 := by omega
    rw [h4] at hp
    exact (by decide:¬Nat.Prime 9) hp
  have hK := topSize_bound h hh h6
  have hKo:Odd K := by
    unfold K topSize
    split_ifs
    · exact ⟨h+4,by omega⟩
    · exact ⟨h+1,by omega⟩
  have hpo:Odd p := ⟨h,rfl⟩
  letI : NeZero K := ⟨by omega⟩
  have hcK : Fintype.card (ZMod K)=K := ZMod.card _
  have hcp : Fintype.card (ZMod p)=p := ZMod.card _
  have hKb:K<2*p-2 := by obtain ⟨k,hk⟩ := hKo; dsimp [p] at *; omega
  apply from_tags (t:=p) (G:=ZMod K) (H:=ZMod p) (by omega) (by intro _; exact h7) (by rw [hcK]; omega) (by rw [hcp]; omega)
    (by rw [hcK]; exact hKb) (by rw [hcp]; omega) (by rwa [hcK]) (by rwa [hcp])
    label (CyclePilotFourfoldPrimeLabels.label_sound hp h7) label_reflect label_sector CyclePilotFourfoldPrimeLabels.label_zero_iff label_same_parity
    (fourfold_nonsquare hpo) B0 hB0

open CyclePilotFourfoldPowerTags CyclePilotFourfoldTopDigit

/-- Generic odd-core signed sector construction, without the old
finite-time cycle law. -/
theorem sector (m:ℕ) [NeZero m] [NeZero (4*m)] (hm:7≤m) (ho:Odd m)
    {G H:Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype H] [DecidableEq H] [AddCommGroup H]
    (hG:1<Fintype.card G) (hH:1<Fintype.card H) (hGb:Fintype.card G<2*m-2) (hHb:Fintype.card H<2*m-2)
    (hGo:Odd (Fintype.card G)) (hHo:Odd (Fintype.card H))
    (F:ZMod m→G) (S:ZMod m→H)
    (hFr:∀ c,F (-c)=F c) (hSr:∀ c,S (-c)=-S c)
    (hF0:∀ c,F c≠0) (hS0:∀ c,S c=0↔c=0)
    (hFi:∀ c d:ZMod m,∀ a b:ℤ,(a=1∨a= -1)→(b=1∨b= -1)→a • F c=b • F d→a=b∧(c=d∨c= -d))
    (hSi:Function.Injective S)
    (hFf:∀ p:ℕ,Nat.Prime p→p∣m→∀ c:ZMod m,∑ l:Fin p,F (c+((4*(m/p)*l.val:ℕ):ZMod m))=0)
    (hSf:∀ p:ℕ,Nat.Prime p→p∣m→∀ c:ZMod m,∑ l:Fin p,S (c+((4*(m/p)*l.val:ℕ):ZMod m))=0)
    (B0:ℝ) (hB0:0≤B0) : lateLaw (4*m) B0 := by
  have hns:=fourfold_nonsquare ho
  obtain ⟨t,rfl⟩ := ho
  let g := CyclePilotFourfoldSectorTags.label F S
  exact from_tags (by omega) (fun _=>hm) hG hH hGb hHb hGo hHo g
    (CyclePilotFourfoldSectorTags.label_sound F S hFr hSr hF0 hS0 hFf hSf)
    (CyclePilotFourfoldSectorTags.label_reflect F S hFr hSr)
    (CyclePilotFourfoldSectorTags.label_sector F S)
    (CyclePilotFourfoldSectorTags.label_zero F S hF0 hS0)
    (CyclePilotFourfoldSectorTags.label_same_parity F S hFi hSi hSr) hns B0 hB0

/-- All positive-exponent lifts of an odd prime core (k≥1 means core
p^(k+1)). The sector size slack is at least q−2 where q=p^k. -/
theorem power (h k:ℕ) (hp:Nat.Prime (2*h+1)) (hk:0<k) (B0:ℝ) (hB0:0≤B0) : lateLaw (4*((2*h+1)^k*(2*h+1))) B0 := by
  classical
  let p := 2*h+1
  let q := p^k
  let m := q*p
  let K := modulus h
  let A := Fin k→ZMod p
  have hp3:3≤p := by have := hp.two_le; dsimp [p]; omega
  have hq:3≤q := hp3.trans (Nat.le_self_pow (by omega) _)
  have hm:7≤m := by dsimp [m]; nlinarith
  obtain ⟨hK,hK'⟩ := modulus_bound h hp
  letI : NeZero K := ⟨by omega⟩
  have hKo:Odd K := by
    unfold K modulus topSize
    split_ifs
    · exact ⟨4,by omega⟩
    · exact ⟨h+4,by omega⟩
    · exact ⟨h+1,by omega⟩
  have hpo:Odd p := ⟨h,rfl⟩
  have hqo:Odd q := hpo.pow
  have hmo:Odd m := hqo.mul hpo
  have hA:Fintype.card A=q := by simp [A,q,Fintype.card_fun,ZMod.card]
  have hG:Fintype.card (A×ZMod K)=q*K := by simp [hA,Fintype.card_prod,ZMod.card]
  have hH:Fintype.card (A×ZMod p)=m := by simp [m,hA,Fintype.card_prod,ZMod.card]
  have hGb:q*K<2*m-2 := by
    have h' := Nat.mul_le_mul_left q hK'
    rw [Nat.mul_sub_left_distrib,Nat.mul_one] at h'
    have hh:q*(2*p)=2*m := by dsimp [m]; ring
    change q*K≤q*(2*p)-q at h'
    rw [hh] at h'
    omega
  apply sector m hm hmo (G:=A×ZMod K) (H:=A×ZMod p) (by rw [hG]; nlinarith) (by rw [hH]; omega)
    (by rwa [hG]) (by rw [hH]; omega) (by rw [hG]; exact hqo.mul hKo) (by rwa [hH])
    cosineTag sineTag cosineTag_reflect sineTag_reflect cosineTag_nonzero sineTag_zero_iff cosineTag_signed_inj sineTag_injective
    (cosineTag_physical_fibre hp) (sineTag_physical_fibre hp) B0 hB0

/-- Complete infinite prime-power odd-core fourfold family, including
initial W12/W20 certificates. -/
theorem all_prime_power (p k:ℕ) (hp:p.Prime) (ho:Odd p) (hk:0<k)
    (B0:ℝ) (hB0:0≤B0) : ∀ [NeZero (4*p^k)],lateLaw (4*p^k) B0 := by
  intro inst
  obtain ⟨h,rfl⟩ := ho
  cases k with
  | zero=>omega
  | succ k=>
    by_cases h0:k=0
    · subst k
      have he : 4*(2*h+1)^(0+1)=4*(2*h+1) := by simp
      apply (lateLaw_congr he B0).mpr
      by_cases h3:2*h+1=3
      · have he:4*(2*h+1)=12 := by omega
        exact (lateLaw_congr he B0).mpr (WheelEvenSeed12.late B0 hB0)
      by_cases h5:2*h+1=5
      · have he:4*(2*h+1)=20 := by omega
        exact (lateLaw_congr he B0).mpr (WheelEvenSeed20.late B0 hB0)
      have hh:7≤2*h+1 := by have := hp.two_le; omega
      exact prime_large h hp hh B0 hB0
    · simpa only [pow_succ] using power h k hp (Nat.pos_of_ne_zero h0) B0 hB0

#print axioms all_prime_power
#print axioms prime_large
#print axioms power
end WheelFourfoldPrimePower
