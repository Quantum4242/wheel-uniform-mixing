import WheelTwiceOddResidue
import WheelEvenSeed18

noncomputable section
namespace WheelTwiceOddPrimePower
open scoped BigOperators
open Finset WheelOddFamilies CyclePilotCharacterWindow CyclePilotCorrelation
open CyclePilotProjection CyclePilotAxis CyclePilotRadical CyclePilotResidueBlock CyclePilotFullRootLabel CyclePilotPrimeList
set_option maxHeartbeats 2000000

/-- The constant prime charge is legal on every odd prime-power core,
by the same harmonic criterion used for general spectral labels. -/
theorem charge_sound {p k:ℕ} [NeZero p] [NeZero (p^k*p)]
    (hp:p.Prime) (ho:Odd p) :
    sound (lam (N:=p^k*p)) (fun _=> (1:ZMod p)) := by
  have hcov (r:ℕ) (hr:r.Prime) (hd:r∣p^k*p) : r=p := by
    have ht:r∣p := hr.dvd_of_dvd_pow (by simpa only [pow_succ] using hd : r∣p^(k+1))
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp ht
  intro w hw
  apply real_relation_all_orders (by have := hp.one_lt; have := pow_pos hp.pos k; nlinarith) w (fun _=> (1:ZMod p)) _ (by simp)
  · intro r hr hd j
    have ee:=hcov r hr hd
    subst r
    simp [Fintype.card_fin]
  · intro j hj
    exact False.elim (odd_eigenvalue_ne_zero (ho.pow.mul ho) j hj)
  · simp only [freq] at hw
    simp only [eigenvalue_real]
    exact_mod_cast hw

private theorem charge_ne {p:ℕ} [NeZero p] (hp:3≤p) : (1:ZMod p)≠ -1 := by
  intro h
  have he : (2:ZMod p)=0 := by linear_combination h
  have hv:=congrArg ZMod.val he
  rw [ZMod.val_zero] at hv
  change ((2:ℕ):ZMod p).val=0 at hv
  rw [ZMod.val_natCast_of_lt (by omega:p>2)] at hv
  omega

/-- All p^(k+1) cores for p≥5, k≥1. The exact same radial label
construction used for odd cycles now separates the signed odd sheets. -/
theorem large {p k:ℕ} (hp:p.Prime) (hp5:5≤p) (hk:0<k)
    (B:ℝ) (hB:0≤B) : ∀ [NeZero (2*(p^k*p))],lateLaw (2*(p^k*p)) B := by
  classical
  intro inst
  let M:=p^k
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero M := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (M*p) := ⟨mul_ne_zero (NeZero.ne M) hp.ne_zero⟩
  have ho:Odd p := hp.odd_of_ne_two (by omega)
  have hMo:Odd M := ho.pow
  have hM5:5≤M := hp5.trans (Nat.le_self_pow (by omega) p)
  obtain ⟨b,hb⟩:=hMo
  have hMb:M=2*b+1 := by omega
  obtain ⟨L,hLo,hbL,hLM⟩:=exists_auxiliary_modulus M b hMb hM5
  letI : NeZero L := ⟨by omega⟩
  have hsq:Squarefree p := hp.squarefree
  have hcov (r:ℕ) (hr:r.Prime) (hd:r∣M*p) : r∣p := by
    exact hr.dvd_of_dvd_pow (by simpa [M,pow_succ] using hd : r∣p^(k+1))
  obtain ⟨G,hGs,hGi,hGf⟩:=same_coordinate_label (N:=p) hp.one_lt
    (fun r hr hd=>by have := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd; omega)
  have hcard:Fintype.card (Coordinates p)=p := coordinates_card hsq
  have hsize:Fintype.card (Coordinates p)*L<M*p-1 := by
    rw [hcard]
    have hh := Nat.mul_le_mul_right p (show L+1≤M by omega)
    rw [add_mul,one_mul,mul_comm L p] at hh
    omega
  apply WheelTwiceOddResidue.residue_late (M:=M) (N:=p) (F:=Coordinates p) (C:=ZMod p)
    hp.one_lt ho (show Odd M from ⟨b,by omega⟩) hM5 hsq (by rwa [hcard]) (by rw [hcard]; omega) hcov
    (fun a=>G (primeCoordinates a)) actualH _ _ (actualH_injective ho hsq) _ (actualH_fibre_zero ho hsq)
    L b hMb hLo hbL hsize (by rwa [ZMod.card]) 1 (charge_ne (by omega)) (charge_sound hp ho) B hB
  · intro a
    change G (axisPoint primeAxis_dvd (-a))=G (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg,hGs]
  · intro a c h
    exact axis_label_reflection_injective primeAxis_dvd hsq primeAxis_cover G hGi a c h
  · intro r hr hd a
    obtain ⟨i,hi⟩:=primeAxis_cover r hr hd
    subst r
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) G hGf i a

#print axioms large
end WheelTwiceOddPrimePower
