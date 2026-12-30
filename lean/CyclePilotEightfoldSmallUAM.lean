import CyclePilotEightfoldSmall
import CyclePilotCorrelatedMassMargin
import CyclePilotProductCharacters
import CyclePilotFourfoldPrimeUAM
/-! Physical synthesis from any smaller top group of order 3p. -/
noncomputable section
namespace CyclePilotEightfoldSmallUAM
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCharacterWindow CyclePilotCorrelatedCycle
open CyclePilotCorrelatedCategories CyclePilotProductCharacters CyclePilotFourfoldPrimeUAM
open CyclePilotFourfoldPowerTags CyclePilotEightfoldGeneric CyclePilotEightfoldSmall
variable {h k : ℕ} {B : Type*} [AddCommGroup B] [Fintype B]
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "mp" => (q*p)
local notation "N8" => (8*mp)
local notation "A" => (Fin k → ZMod p)
local notation "G" => (A×B)
local notation "H" => ((A×ZMod p)×ZMod 3)
theorem finiteUniform_small (T : Top h B) (hp : Nat.Prime p)
    (χB : B→AddChar B Circle) (hsymB : ∀ a x,χB a x=χB x a)
    (hsepB : ∀ x,x≠0 → ∃ a,χB a x≠1) (hB : Fintype.card B=3*p) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N8,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (N8 : ℕ) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hq : 0<q := q_pos
  have hm : 3≤mp := hp3.trans (Nat.le_mul_of_pos_left _ hq)
  let χA : A→AddChar A Circle := piChar (N:=fun _ : Fin k => p)
  let χAP : (A×ZMod p)→AddChar (A×ZMod p) Circle := prodChar χA (cyclicChar p)
  let χG : G→AddChar G Circle := prodChar χA χB
  let χH : H→AddChar H Circle := prodChar χAP (cyclicChar 3)
  have hsymA : ∀ a x : A,χA a x=χA x a := piChar_sym
  have hsepA : ∀ x : A,x≠0 → ∃ a,χA a x≠1 := piChar_sep
  have hsymAP := prodChar_sym χA (cyclicChar p) hsymA (cyclicChar_sym p)
  have hsepAP := prodChar_sep χA (cyclicChar p) hsymA (cyclicChar_sym p) hsepA (cyclicChar_sep p)
  have hsymG := prodChar_sym χA χB hsymA hsymB
  have hsymH := prodChar_sym χAP (cyclicChar 3) hsymAP (cyclicChar_sym 3)
  have hsepG := prodChar_sep χA χB hsymA hsymB hsepA hsepB
  have hsepH := prodChar_sep χAP (cyclicChar 3) hsymAP (cyclicChar_sym 3) hsepAP (cyclicChar_sep 3)
  let I := {a : G // a≠0}
  let J := {a : H // a≠0}
  have hA : Fintype.card A=q := by simp [Fintype.card_fun,ZMod.card]
  have hG : Fintype.card G=3*mp := by simp [hA,Fintype.card_prod,hB]; ring
  have hH : Fintype.card H=3*mp := by simp [hA,Fintype.card_prod,ZMod.card]; ring
  have hIc : Fintype.card I+1=3*mp := by
    rw [← hG]
    have hpos : 0<Fintype.card G := Fintype.card_pos
    have hpos' : 0<q*p*3 := by positivity
    change Fintype.card {a : G // ¬ a=0}+1=Fintype.card G
    rw [Fintype.card_subtype_compl (fun a : G => a=0),Fintype.card_subtype_eq]
    omega
  have hJc : Fintype.card J+1=3*mp := by
    rw [← hH]
    have hpos : 0<Fintype.card H := Fintype.card_pos
    have hpos' : 0<q*p*3 := by positivity
    simp [J,Fintype.card_subtype_compl,hA,Fintype.card_prod,ZMod.card]
    omega
  have hEmin : 2≤3*mp := by omega
  have hOmin : 2≤3*mp := by omega
  have hI : 0<Fintype.card I := by omega
  have hJ : 0<Fintype.card J := by omega
  have hIR : (Fintype.card I:ℝ)+1=((3*mp:ℕ):ℝ) := by
    have hh := congrArg (fun x : ℕ => (x:ℝ)) hIc
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hJR : (Fintype.card J:ℝ)+1=((3*mp:ℕ):ℝ) := by
    have hh := congrArg (fun x : ℕ => (x:ℝ)) hJc
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hL : (2:ℝ)<((4*mp:ℕ):ℝ) := by exact_mod_cast (by omega : 2<4*mp)
  have hE : (1:ℝ)<((3*mp:ℕ):ℝ) := by exact_mod_cast (by omega : 1<3*mp)
  have hO : (1:ℝ)<((3*mp:ℕ):ℝ) := by exact_mod_cast (by omega : 1<3*mp)
  have hEL : ((3*mp:ℕ):ℝ)<((4*mp:ℕ):ℝ)-1 := by
    have hh : ((3*mp:ℕ):ℝ)+1<((4*mp:ℕ):ℝ) := by exact_mod_cast (by omega : 3*mp+1<4*mp)
    linarith
  have hOL : ((3*mp:ℕ):ℝ)<((4*mp:ℕ):ℝ)-1 := by
    have hh : ((3*mp:ℕ):ℝ)+1<((4*mp:ℕ):ℝ) := by exact_mod_cast (by omega : 3*mp+1<4*mp)
    linarith
  have hpos (s t : Bool) : 0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1)
      (within (4*mp)) (cross (4*mp)) s t := by
    rw [hIR,hJR]
    exact parity_mass_margin _ _ _ hL hE hO hEL hOL s t
  let D := pack (k:=k) T hp3
  exact finiteUniform_correlated_order (n:=N8) (m:=4*mp) (by ring) (by omega) ⟨2*mp,by ring⟩
    hI hJ (fun a:I=>χG a.val) (fun a:J=>χH a.val)
    (nonzero_sum χG hsymG hsepG) (nonzero_sum χH hsymH hsepH)
    (label D) (label_sound D hp) (label_sector D) (label_zero_iff D) (label_same_parity D) hpos

#print axioms finiteUniform_small
end CyclePilotEightfoldSmallUAM
