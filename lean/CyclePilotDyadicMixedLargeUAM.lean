import CyclePilotDyadicMixedLargePack
import CyclePilotCompactEightfoldRoot15
/-! Actual larger mixed dyadic uniform mixing from any compact signed
squarefree root data. In particular radical 15 is unconditional. -/
noncomputable section
namespace CyclePilotDyadicMixedLargeUAM
open scoped BigOperators
open Finset CyclePilotDyadicMixedPhysical CyclePilotDyadicMixedMask CyclePilotDyadicMixedRegular CyclePilotResidueBlock
open CyclePilotCompactEightfold CyclePilotRadical CyclePilotProductCharacters CyclePilotFourfoldPrimeUAM AddChar
variable {a m : ℕ} [NeZero m] {E O : Type*} [AddCommGroup E] [AddCommGroup O] [Fintype E] [Fintype O]
local notation "tt" => (2^a)
local notation "RR" => (tt+1)
local notation "NN" => (8*tt*m)

private theorem high_margin (t m e : ℕ) (ht : 4≤t) (hm : 3≤m)
    (he : 1<e ∧ e≤3*m) : 1<e*(t+1) ∧ e*(t+1)<4*t*m-1 := by
  have hmul := Nat.mul_le_mul_right m (show 3*(t+1)+1≤4*t by omega)
  rw [show (3*(t+1)+1)*m=3*m*(t+1)+m by ring] at hmul
  have hsize : 3*m*(t+1)<4*t*m-1 := by omega
  have hh := Nat.mul_le_mul_right (t+1) he.2
  have h1 : e≤e*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem finiteUniform_high_data (ha : 2≤a) (hm : 3≤m) (ho : Odd m)
    (B : RowData m E O) (V : RegularData m E)
    (hE : 1<Fintype.card E ∧ Fintype.card E≤3*m)
    (hO : 1<Fintype.card O ∧ Fintype.card O≤3*m)
    (χE : E→AddChar E Circle) (χO : O→AddChar O Circle)
    (hχEs : ∀ a x,χE a x=χE x a) (hχOs : ∀ a x,χO a x=χO x a)
    (hχEp : ∀x:E,x≠0 → ∃ a,χE a x≠1) (hχOp : ∀x:O,x≠0 → ∃ a,χO a x≠1) :
    residueLaw NN := by
  classical
  have ht4 : 4≤tt := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) ha
    norm_num at hh
    exact hh
  have ht : 0<tt := by omega
  have hoR : Odd RR := by
    obtain ⟨b,hb⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
    rw [hb,pow_succ]
    exact ⟨2^b,by ring⟩
  let W : Mask m RR := allMask ho hoR
  let P : Pack a m (E×ZMod RR) (O×ZMod RR) :=
    CyclePilotDyadicMixedLargePack.pack (a:=a) B V W hoR ht
  have hGE : 1<Fintype.card (E×ZMod RR) ∧ Fintype.card (E×ZMod RR)<4*tt*m-1 := by
    rw [Fintype.card_prod,ZMod.card]
    exact high_margin tt m (Fintype.card E) ht4 hm hE
  have hGO : 1<Fintype.card (O×ZMod RR) ∧ Fintype.card (O×ZMod RR)<4*tt*m-1 := by
    rw [Fintype.card_prod,ZMod.card]
    exact high_margin tt m (Fintype.card O) ht4 hm hO
  let χG : (E×ZMod RR)→AddChar (E×ZMod RR) Circle := prodChar χE (cyclicChar RR)
  let χH : (O×ZMod RR)→AddChar (O×ZMod RR) Circle := prodChar χO (cyclicChar RR)
  have hGs : ∀ x y, χG x y=χG y x := prodChar_sym χE (cyclicChar RR) hχEs (cyclicChar_sym RR)
  have hHs : ∀ x y, χH x y=χH y x := prodChar_sym χO (cyclicChar RR) hχOs (cyclicChar_sym RR)
  have hGp : ∀ x,x≠0 → ∃ y,χG y x≠1 := prodChar_sep χE (cyclicChar RR) hχEs (cyclicChar_sym RR) hχEp (cyclicChar_sep RR)
  have hHp : ∀ x,x≠0 → ∃ y,χH y x≠1 := prodChar_sep χO (cyclicChar RR) hχOs (cyclicChar_sym RR) hχOp (cyclicChar_sep RR)
  exact finiteUniform_packed (a:=a) (m₀:=m) ho P χG χH hGs hHs hGp hHp hGE hGO

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F S : Type*} [AddCommGroup F] [AddCommGroup S] [Fintype F] [Fintype S]
theorem finiteUniform_high_root (a : ℕ) (ha : 2≤a) (R : RootData N F S)
    (hN : 3≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (hFc : Fintype.card F=N) (hSc : Fintype.card S=N)
    (χF : F→AddChar F Circle) (χS : S→AddChar S Circle)
    (hχFs : ∀ a x,χF a x=χF x a) (hχSs : ∀ a x,χS a x=χS x a)
    (hχFp : ∀x:F,x≠0 → ∃ a,χF a x≠1) (hχSp : ∀x:S,x≠0 → ∃ a,χS a x≠1) :
    residueLaw (8*2^a*(M*N)) := by
  classical
  have hm : 3≤M*N := hN.trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  let B : RowData (M*N) ((F×ZMod 3)×ZMod M) ((S×ZMod M)×ZMod 3) :=
    CyclePilotCompactEightfold.lift (M:=M) R hoN hsq hoM hcover
  let V : RegularData (M*N) ((F×ZMod 3)×ZMod M) := liftRegular (M:=M) R hoN hsq hoM hcover
  have hE : Fintype.card ((F×ZMod 3)×ZMod M)=3*(M*N) := by
    simp only [Fintype.card_prod,ZMod.card,hFc]; ring
  have hO : Fintype.card ((S×ZMod M)×ZMod 3)=3*(M*N) := by
    simp only [Fintype.card_prod,ZMod.card,hSc]; ring
  let χF3 := prodChar χF (cyclicChar 3)
  let χSM := prodChar χS (cyclicChar M)
  have hF3s := prodChar_sym χF (cyclicChar 3) hχFs (cyclicChar_sym 3)
  have hSMs := prodChar_sym χS (cyclicChar M) hχSs (cyclicChar_sym M)
  have hF3p := prodChar_sep χF (cyclicChar 3) hχFs (cyclicChar_sym 3) hχFp (cyclicChar_sep 3)
  have hSMp := prodChar_sep χS (cyclicChar M) hχSs (cyclicChar_sym M) hχSp (cyclicChar_sep M)
  exact finiteUniform_high_data (a:=a) (m:=M*N) ha hm (hoM.mul hoN) B V
    (by rw [hE]; omega) (by rw [hO]; omega)
    (prodChar χF3 (cyclicChar M)) (prodChar χSM (cyclicChar 3))
    (prodChar_sym χF3 _ hF3s (cyclicChar_sym M)) (prodChar_sym χSM _ hSMs (cyclicChar_sym 3))
    (prodChar_sep χF3 _ hF3s (cyclicChar_sym M) hF3p (cyclicChar_sep M))
    (prodChar_sep χSM _ hSMs (cyclicChar_sym 3) hSMp (cyclicChar_sep 3))

theorem finiteUniform_high_root15 (a M : ℕ) [NeZero M] [NeZero (M*15)]
    (ha : 2≤a) (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*15 → p∣15) :
    residueLaw (8*2^a*(M*15)) := by
  classical
  exact finiteUniform_high_root (M:=M) (N:=15) a ha data15 (by decide) (by decide)
    (by change Squarefree (3*5); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 5)];
        exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩)
    hoM hcover (by decide) (by decide)
    (prodChar (cyclicChar 3) (cyclicChar 5)) (prodChar (cyclicChar 3) (cyclicChar 5))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 5))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 5))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 5) (cyclicChar_sep 3) (cyclicChar_sep 5))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 5) (cyclicChar_sep 3) (cyclicChar_sep 5))

theorem finiteUniform_high_radical15 (a : ℕ) (ha : 2≤a) (ho : Odd m) (hr : radical m=15) :
    residueLaw (8*2^a*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*15) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  have hcover : ∀ p : ℕ,Nat.Prime p → p∣excess m*15 → p∣15 := by
    intro p hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*2^a*n) hprod)
    (finiteUniform_high_root15 a (excess m) ha (excess_odd ho) hcover)

#print axioms finiteUniform_high_data
#print axioms finiteUniform_high_root
#print axioms finiteUniform_high_radical15
end CyclePilotDyadicMixedLargeUAM
