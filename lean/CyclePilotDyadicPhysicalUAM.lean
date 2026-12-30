import CyclePilotDyadicPhysical
/-! General positive-time correlated synthesis for any checked dyadic row
data with strict sector-cardinality margin. -/
noncomputable section
namespace CyclePilotDyadicPhysical
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotProjection CyclePilotFourfoldPowerTags CyclePilotCharacterWindow
open CyclePilotCorrelatedCycle CyclePilotCorrelatedCategories
open CyclePilotFourfoldPrimeUAM CyclePilotProductCharacters AddChar
variable {a h k : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
local notation "t" => (2^a)
local notation "D" => (8*t)
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "mp" => (q*p)
local notation "N" => (D*mp)
local notation "L" => (4*t*mp)

theorem finiteUniform_packed (B : Pack a h k G H) (hp : Nat.Prime p)
    (χG : G→AddChar G Circle) (χH : H→AddChar H Circle)
    (hsymG : ∀ a x,χG a x=χG x a) (hsymH : ∀ a x,χH a x=χH x a)
    (hsepG : ∀ x,x≠0 → ∃ a,χG a x≠1) (hsepH : ∀ x,x≠0 → ∃ a,χH a x≠1)
    (hG : 1<Fintype.card G ∧ Fintype.card G<L-1)
    (hH : 1<Fintype.card H ∧ Fintype.card H<L-1) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ tau ∈ T, 0 < tau) ∧
      (∀ tau ∈ T, 0 ≤ w tau) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun tau => w tau * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj tau i j))).sum =
          1 / (N : ℕ) := by
  classical
  let I := {a : G // a≠0}
  let J := {a : H // a≠0}
  have hIc : Fintype.card I+1=Fintype.card G := by
    change Fintype.card {a:G // ¬ a=0}+1=Fintype.card G
    rw [Fintype.card_subtype_compl (fun a : G => a=0),Fintype.card_subtype_eq]
    omega
  have hJc : Fintype.card J+1=Fintype.card H := by
    change Fintype.card {a:H // ¬ a=0}+1=Fintype.card H
    rw [Fintype.card_subtype_compl (fun a : H => a=0),Fintype.card_subtype_eq]
    omega
  have hI : 0<Fintype.card I := by omega
  have hJ : 0<Fintype.card J := by omega
  have hIR : (Fintype.card I:ℝ)+1=Fintype.card G := by exact_mod_cast hIc
  have hJR : (Fintype.card J:ℝ)+1=Fintype.card H := by exact_mod_cast hJc
  have hL : (2:ℝ)<(L:ℕ) := by exact_mod_cast (by omega : 2<L)
  have hE : (1:ℝ)<Fintype.card G := by exact_mod_cast hG.1
  have hO : (1:ℝ)<Fintype.card H := by exact_mod_cast hH.1
  have hEL : (Fintype.card G:ℝ)<((L:ℕ):ℝ)-1 := by
    have hh : (Fintype.card G:ℝ)+1<((L:ℕ):ℝ) := by exact_mod_cast (by omega : Fintype.card G+1<L)
    linarith
  have hOL : (Fintype.card H:ℝ)<((L:ℕ):ℝ)-1 := by
    have hh : (Fintype.card H:ℝ)+1<((L:ℕ):ℝ) := by exact_mod_cast (by omega : Fintype.card H+1<L)
    linarith
  have hpos (s u : Bool) : 0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1)
      (within L) (cross L) s u := by
    rw [hIR,hJR]
    exact parity_mass_margin _ _ _ hL hE hO hEL hOL s u
  exact finiteUniform_correlated_order (n:=N) (m:=L) (by ring) (by omega) ⟨2*t*mp,by ring⟩
    hI hJ (fun a:I=>χG a.val) (fun a:J=>χH a.val)
    (nonzero_sum χG hsymG hsepG) (nonzero_sum χH hsymH hsepH)
    (label B) (label_sound B hp) (label_sector B) (label_zero_iff B) (label_same_parity B) hpos
#print axioms finiteUniform_packed
end CyclePilotDyadicPhysical
