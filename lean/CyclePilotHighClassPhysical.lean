import CyclePilotHighClassPackFinal
import CyclePilotSixteenPhysical

/-! All high dyadic orders with any odd prime at least five; no prime gap
or compact-root cardinality premise. -/
noncomputable section
namespace CyclePilotHighClass
open scoped BigOperators
open Finset CyclePilotSixteenMixed CyclePilotTuple CyclePilotPrimeList CyclePilotRadical
open CyclePilotProductCharacters CyclePilotDyadicMixedPhysical CyclePilotDyadicMixedMask AddChar
variable {N M : ℕ} [NeZero N] [NeZero M] [NeZero (M*N)]
theorem finiteUniform_high_tuple (a : ℕ) (ha : 3≤a)
    (hN : 3≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (B : Basic (orderedPrimes N)) : residueLaw (8*2^a*(M*N)) := by
  classical
  let t := 2^a
  let k := t/2-1
  obtain ⟨b,hb⟩ : ∃ b,a=b+3 := ⟨a-3,by omega⟩
  have ht : t=8*2^b := by dsimp [t]; rw [hb,pow_add]; ring
  have hp : 0 < (2:ℕ)^b := by positivity
  have ht8 : 8≤t := by omega
  have hk : k=4*2^b-1 := by dsimp [k]; omega
  have hk3 : 3≤k := by omega
  have hkOdd : Odd k := ⟨2*2^b-1,by omega⟩
  letI : NeZero k := ⟨by omega⟩
  let F := Tuple (orderedPrimes N)
  let A := (F×ZMod 7)×ZMod M
  let G := A×ZMod k
  let W : Mask (M*N) k := allMask (hoM.mul hoN) hkOdd
  let D : HighRows (M*N) A :=
    liftHigh (CyclePilotSixteenLift.tupleRoot hoN hsq B) hoN hsq hoM hcover
  let P : Pack a (M*N) G G := pack (a:=a) D W ht8
  let χ := tupleChar (orderedPrimes N)
  let χ7 := cyclicChar 7
  let χM := cyclicChar M
  let χk := cyclicChar k
  let χF7 := prodChar χ χ7
  let χA := prodChar χF7 χM
  let χG : G→AddChar G Circle := prodChar χA χk
  have hF7s := prodChar_sym χ χ7 (tupleChar_sym _) (cyclicChar_sym 7)
  have hF7p := prodChar_sep χ χ7 (tupleChar_sym _) (cyclicChar_sym 7)
    (tupleChar_sep _) (cyclicChar_sep 7)
  have hAs := prodChar_sym χF7 χM hF7s (cyclicChar_sym M)
  have hAp := prodChar_sep χF7 χM hF7s (cyclicChar_sym M) hF7p (cyclicChar_sep M)
  have hGs : ∀ x y,χG x y=χG y x := prodChar_sym χA χk hAs (cyclicChar_sym k)
  have hGp : ∀ x,x≠0 → ∃ y,χG y x≠1 := prodChar_sep χA χk hAs (cyclicChar_sym k) hAp (cyclicChar_sep k)
  have hFc : Fintype.card F=N := (card_tuple (orderedPrimes N)).trans (ordered_product N hsq)
  have hGc : Fintype.card G=7*N*M*k := by
    dsimp [G,A]
    simp only [Fintype.card_prod,ZMod.card,hFc]
    ring
  have hm : 3≤M*N := hN.trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  have hcard : 1 < Fintype.card G ∧ Fintype.card G < 4*2^a*(M*N)-1 := by
    rw [hGc]
    have hh := Nat.mul_le_mul_right (M*N) (show 7*k+1≤4*t by dsimp [k]; omega)
    rw [Nat.add_mul,one_mul,
      show 7*k*(M*N)=7*N*M*k by ring] at hh
    have hM : 0 < M := NeZero.pos M
    have hNk : N≤N*M*k :=
      (Nat.le_mul_of_pos_right _ hM).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hlow : N≤7*N*M*k := by
      have hh := Nat.mul_le_mul_right (M*k) (show N≤7*N by omega)
      rw [show N*(M*k)=N*M*k by ring,show 7*N*(M*k)=7*N*M*k by ring] at hh
      exact hNk.trans hh
    change 1 < 7*N*M*k ∧ 7*N*M*k < 4*t*(M*N)-1
    omega
  exact finiteUniform_packed (a:=a) (m₀:=M*N) (hoM.mul hoN) P χG χG hGs hGs hGp hGp hcard hcard

theorem finiteUniform_high_large_prime (a : ℕ) (ha : 3≤a) {m : ℕ} [NeZero m]
    (ho : Odd m) (hlarge : ∃p : ℕ,Nat.Prime p ∧ p∣m ∧ 5≤p) : residueLaw (8*2^a*m) := by
  obtain ⟨p,hp,hpd,hp5⟩ := hlarge
  have hprod := excess_mul_radical m
  letI : NeZero (radical m) := ⟨by intro h; rw [h,mul_zero] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  have hpr := radical_prime_cover (NeZero.ne m) hp hpd
  have hN : 3≤radical m := by have := Nat.le_of_dvd (NeZero.pos (radical m)) hpr; omega
  have hcover (p : ℕ) (hp : Nat.Prime p) (hd : p∣excess m*radical m) : p∣radical m := by
    rw [hprod] at hd
    exact radical_prime_cover (NeZero.ne m) hp hd
  obtain ⟨B⟩ := CyclePilotSixteenLift.basic_exists (N:=radical m) (radical_odd ho) ⟨p,hp,hpr,hp5⟩
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*2^a*n) hprod)
    (finiteUniform_high_tuple (M:=excess m) a ha hN (radical_odd ho) (radical_squarefree m)
      (excess_odd ho) hcover B)
#print axioms finiteUniform_high_tuple
#print axioms finiteUniform_high_large_prime
end CyclePilotHighClass
