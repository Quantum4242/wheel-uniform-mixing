import CyclePilotDyadicLargePack
/-! Unconditional UAM for all dyadic factors D≥32 times an odd prime
power. The two sector orders are both 3m(D/8+1). -/
noncomputable section
namespace CyclePilotDyadicLargeUAM
open scoped BigOperators
open Finset CyclePilotEightfoldSmall CyclePilotDyadicMarkers CyclePilotDyadicPhysical
open CyclePilotFourfoldPowerTags CyclePilotProductCharacters CyclePilotFourfoldPrimeUAM AddChar
variable {a h k : ℕ} {B : Type*} [AddCommGroup B] [Fintype B]
local notation "tt" => (2^a)
local notation "RR" => (tt+1)
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "mp" => (q*p)
local notation "NN" => (8*tt*mp)
local notation "A" => (Fin k→ZMod p)
local notation "G" => ((A×B)×ZMod RR)
local notation "H₀" => ((A×ZMod p)×ZMod 3)
local notation "H" => (H₀×ZMod RR)

theorem finiteUniform_large (T : Top h B) (hp : Nat.Prime p) (ha : 2≤a)
    (hn : ∀ a b,T.U a≠ -T.U b)
    (χB : B→AddChar B Circle) (hsymB : ∀ a x,χB a x=χB x a)
    (hsepB : ∀ x,x≠0 → ∃ a,χB a x≠1) (hB : Fintype.card B=3*p) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ tau ∈ T, 0 < tau) ∧
      (∀ tau ∈ T, 0 ≤ w tau) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod NN,
        (T.map (fun tau => w tau * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj tau i j))).sum =
          1 / (NN : ℕ) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hq : 0<q := q_pos
  have hm : 3≤mp := hp3.trans (Nat.le_mul_of_pos_left _ hq)
  have ht4 : 4≤tt := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) ha
    norm_num at hh
    exact hh
  have ht : 0<tt := by omega
  have ho : Odd RR := by
    obtain ⟨b,hb⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]
    exact ⟨2^b,by ring⟩
  let C := CyclePilotDyadicLargePack.pack (a:=a) (k:=k) T ho ht hp3 hn
  let χA : A→AddChar A Circle := piChar (N:=fun _ : Fin k => p)
  let χAB : (A×B)→AddChar (A×B) Circle := prodChar χA χB
  let χAP : (A×ZMod p)→AddChar (A×ZMod p) Circle := prodChar χA (cyclicChar p)
  let χH₀ : H₀→AddChar H₀ Circle := prodChar χAP (cyclicChar 3)
  let χG : G→AddChar G Circle := prodChar χAB (cyclicChar RR)
  let χH : H→AddChar H Circle := prodChar χH₀ (cyclicChar RR)
  have hsymA : ∀ a x : A,χA a x=χA x a := piChar_sym
  have hsepA : ∀ x : A,x≠0 → ∃ a,χA a x≠1 := piChar_sep
  have hsymAB := prodChar_sym χA χB hsymA hsymB
  have hsepAB := prodChar_sep χA χB hsymA hsymB hsepA hsepB
  have hsymAP := prodChar_sym χA (cyclicChar p) hsymA (cyclicChar_sym p)
  have hsepAP := prodChar_sep χA (cyclicChar p) hsymA (cyclicChar_sym p) hsepA (cyclicChar_sep p)
  have hsymH₀ := prodChar_sym χAP (cyclicChar 3) hsymAP (cyclicChar_sym 3)
  have hsepH₀ := prodChar_sep χAP (cyclicChar 3) hsymAP (cyclicChar_sym 3) hsepAP (cyclicChar_sep 3)
  have hsymG := prodChar_sym χAB (cyclicChar RR) hsymAB (cyclicChar_sym RR)
  have hsepG := prodChar_sep χAB (cyclicChar RR) hsymAB (cyclicChar_sym RR) hsepAB (cyclicChar_sep RR)
  have hsymH := prodChar_sym χH₀ (cyclicChar RR) hsymH₀ (cyclicChar_sym RR)
  have hsepH := prodChar_sep χH₀ (cyclicChar RR) hsymH₀ (cyclicChar_sym RR) hsepH₀ (cyclicChar_sep RR)
  have hA : Fintype.card A=q := by simp [ZMod.card]
  have hG : Fintype.card G=3*mp*RR := by simp [hA,hB,Fintype.card_prod,ZMod.card]; ring
  have hH : Fintype.card H=3*mp*RR := by simp [hA,Fintype.card_prod,ZMod.card]; ring
  have hsize : 1<3*mp*RR ∧ 3*mp*RR<4*tt*mp-1 := by
    have hm' : 3*mp≤3*mp*RR := by
      exact Nat.le_mul_of_pos_right _ (by omega)
    have hmul := Nat.mul_le_mul_right mp (show 3*RR+1≤4*tt by omega)
    rw [show (3*RR+1)*mp=3*mp*RR+mp by ring] at hmul
    omega
  exact finiteUniform_packed C hp χG χH hsymG hsymH hsepG hsepH
    (by rwa [hG]) (by rwa [hH])

theorem finiteUniform_all_large (hp : Nat.Prime p) (ha : 2≤a) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ tau ∈ T, 0 < tau) ∧
      (∀ tau ∈ T, 0 ≤ w tau) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod NN,
        (T.map (fun tau => w tau * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj tau i j))).sum =
          1 / (NN : ℕ) := by
  classical
  by_cases hh : h=1
  · subst h
    exact finiteUniform_large (k:=k) CyclePilotEightfoldTernary.top hp ha
      ternary_U_ne_neg (cyclicChar 9) (cyclicChar_sym 9) (cyclicChar_sep 9) (by simp [ZMod.card])
  · have h2 : 2≤h := by have := hp.two_le; omega
    let χB := prodChar (cyclicChar p) (cyclicChar 3)
    have hsym := prodChar_sym (cyclicChar p) (cyclicChar 3) (cyclicChar_sym p) (cyclicChar_sym 3)
    have hsep := prodChar_sep (cyclicChar p) (cyclicChar 3) (cyclicChar_sym p) (cyclicChar_sym 3)
      (cyclicChar_sep p) (cyclicChar_sep 3)
    exact finiteUniform_large (k:=k) (CyclePilotEightfoldNarrow.top hp h2) hp ha
      (narrow_U_ne_neg hp h2) χB hsym hsep (by simp [ZMod.card,Fintype.card_prod,Nat.mul_comm])
#print axioms finiteUniform_large
#print axioms finiteUniform_all_large
end CyclePilotDyadicLargeUAM
