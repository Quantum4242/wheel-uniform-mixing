import CyclePilotDyadicMixedLargeUAM
import CyclePilotCompactEightfoldRoot21
import CyclePilotCompactEightfoldRoot35
import CyclePilotCompactEightfoldRoot105
/-! Additional exact compact squarefree roots imply all larger dyadic
powers for radicals 21, 35 and 105. -/
noncomputable section
namespace CyclePilotDyadicMixedLargeUAM
open CyclePilotCompactEightfold CyclePilotRadical CyclePilotProductCharacters CyclePilotResidueBlock
variable {m : ℕ} [NeZero m]
theorem finiteUniform_high_root21 (a M : ℕ) [NeZero M] [NeZero (M*21)]
    (ha : 2≤a) (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*21 → p∣21) :
    residueLaw (8*2^a*(M*21)) := by
  classical
  exact finiteUniform_high_root (M:=M) (N:=21) a ha data21 (by decide) (by decide)
    (by change Squarefree (3*7); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 7)];
        exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    hoM hcover (by decide) (by decide)
    (prodChar (cyclicChar 3) (cyclicChar 7)) (prodChar (cyclicChar 3) (cyclicChar 7))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 7))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 7))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 7) (cyclicChar_sep 3) (cyclicChar_sep 7))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 7) (cyclicChar_sep 3) (cyclicChar_sep 7))

theorem finiteUniform_high_radical21 (a : ℕ) (ha : 2≤a) (ho : Odd m) (hr : radical m=21) :
    residueLaw (8*2^a*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*21) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  have hcover : ∀ p : ℕ,Nat.Prime p → p∣excess m*21 → p∣21 := by
    intro p hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*2^a*n) hprod)
    (finiteUniform_high_root21 a (excess m) ha (excess_odd ho) hcover)

theorem finiteUniform_high_root35 (a M : ℕ) [NeZero M] [NeZero (M*35)]
    (ha : 2≤a) (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*35 → p∣35) :
    residueLaw (8*2^a*(M*35)) := by
  classical
  exact finiteUniform_high_root (M:=M) (N:=35) a ha data35 (by decide) (by decide)
    (by change Squarefree (5*7); rw [Nat.squarefree_mul (by decide : Nat.Coprime 5 7)];
        exact ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    hoM hcover (by decide) (by decide)
    (prodChar (cyclicChar 5) (cyclicChar 7)) (prodChar (cyclicChar 5) (cyclicChar 7))
    (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7))
    (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7))
    (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7))
    (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7))

theorem finiteUniform_high_radical35 (a : ℕ) (ha : 2≤a) (ho : Odd m) (hr : radical m=35) :
    residueLaw (8*2^a*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*35) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  have hcover : ∀ p : ℕ,Nat.Prime p → p∣excess m*35 → p∣35 := by
    intro p hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*2^a*n) hprod)
    (finiteUniform_high_root35 a (excess m) ha (excess_odd ho) hcover)

theorem finiteUniform_high_root105 (a M : ℕ) [NeZero M] [NeZero (M*105)]
    (ha : 2≤a) (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*105 → p∣105) :
    residueLaw (8*2^a*(M*105)) := by
  classical
  exact finiteUniform_high_root (M:=M) (N:=105) a ha data105 (by decide) (by decide)
    (by change Squarefree (3*(5*7)); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 (5*7)), Nat.squarefree_mul (by decide : Nat.Coprime 5 7)];
        exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    hoM hcover (by decide) (by decide)
    (prodChar (cyclicChar 3) (prodChar (cyclicChar 5) (cyclicChar 7))) (prodChar (cyclicChar 3) (prodChar (cyclicChar 5) (cyclicChar 7)))
    (prodChar_sym _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)))
    (prodChar_sym _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)))
    (prodChar_sep _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)) (cyclicChar_sep 3) (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7)))
    (prodChar_sep _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)) (cyclicChar_sep 3) (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7)))

theorem finiteUniform_high_radical105 (a : ℕ) (ha : 2≤a) (ho : Odd m) (hr : radical m=105) :
    residueLaw (8*2^a*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*105) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  have hcover : ∀ p : ℕ,Nat.Prime p → p∣excess m*105 → p∣105 := by
    intro p hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*2^a*n) hprod)
    (finiteUniform_high_root105 a (excess m) ha (excess_odd ho) hcover)

#print axioms finiteUniform_high_radical21
#print axioms finiteUniform_high_radical35
#print axioms finiteUniform_high_radical105
end CyclePilotDyadicMixedLargeUAM
