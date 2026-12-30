import CyclePilotCompactEightfoldPhysical
/-! Exact compact marked cosine and signed root 21, with kernel-checked tables. -/
open scoped BigOperators
namespace CyclePilotCompactEightfold
open CyclePilotProductCharacters CyclePilotRadical
abbrev F21 := ZMod 3×ZMod 7
def C21 (a : ZMod 21) : F21×ZMod 3 :=
  (![((0,3),1),((1,4),2),((1,4),1),((1,0),1),((2,1),1),((2,5),1),((2,4),2),((0,2),1),((0,6),2),((0,5),1),((0,6),1),((0,6),1),((0,5),1),((0,6),2),((0,2),1),((2,4),2),((2,5),1),((2,1),1),((1,0),1),((1,4),1),((1,4),2)] : Fin 21→F21×ZMod 3) ⟨a.val,ZMod.val_lt a⟩
def V21 (a : ZMod 21) : F21 :=
  (![(0,0),(1,6),(2,4),(2,3),(2,0),(0,5),(1,5),(2,5),(0,6),(1,1),(0,4),(0,3),(2,6),(0,1),(1,2),(2,2),(0,2),(1,0),(1,4),(1,3),(2,1)] : Fin 21→F21) ⟨a.val,ZMod.val_lt a⟩
theorem fibre21 {C : Type*} [AddCommMonoid C] (g : ZMod 21→C)
    (h1 : ∀ a:ZMod 21,∑ l : Fin 3,g (a+(l:ℕ) • (7:ZMod 21))=0)
    (h2 : ∀ a:ZMod 21,∑ l : Fin 7,g (a+(l:ℕ) • (3:ZMod 21))=0)
    (r : ℕ) (hr : Nat.Prime r) (hd : r∣21) (a : ZMod 21) :
    ∑ l : Fin r,g (a+(l:ℕ) • ((21/r:ℕ):ZMod 21))=0 := by
  have he : r∣3*7 := hd
  rcases hr.dvd_mul.mp he with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp h
    subst r
    exact h1 a
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp h
    subst r
    exact h2 a
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V21_reflect : ∀ a,V21 (-a)=-V21 a := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V21_inj : Function.Injective V21 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V21_fibre : ∀ p : ℕ,Nat.Prime p → p∣21 → ∀ a : ZMod 21,
    ∑ l : Fin p,V21 (a+(l:ℕ) • ((21/p:ℕ):ZMod 21))=0 :=
  fibre21 V21 (by decide) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def data21 : RootData 21 F21 F21 where
  C := C21
  U := V21
  V := V21
  Cr := by decide
  Ce := by decide
  Cn := by decide
  Cm := by decide
  Ur := V21_reflect
  Ui := V21_inj
  U0 := by decide
  Vr := V21_reflect
  Vi := V21_inj
  Cf := fibre21 C21 (by decide) (by decide)
  Uf := V21_fibre
  Vf := V21_fibre
theorem finiteUniform_compact_root21 (M : ℕ) [NeZero M] [NeZero (M*21)] [NeZero (8*(M*21))]
    (hoM : Odd M) (hcover : ∀ r : ℕ,Nat.Prime r → r∣M*21 → r∣21) :
    residueLaw (8*(M*21)) := by
  classical
  exact finiteUniform_compact_root (M:=M) (N:=21) data21 (by decide) (by decide)
    (by change Squarefree (3*7); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 7)];
        exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    hoM hcover (by decide) (by decide) (by decide)
    (prodChar (cyclicChar 3) (cyclicChar 7)) (prodChar (cyclicChar 3) (cyclicChar 7))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 7))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 7))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 7) (cyclicChar_sep 3) (cyclicChar_sep 7))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 7) (cyclicChar_sep 3) (cyclicChar_sep 7))
theorem finiteUniform_eightfold_radical21 {m : ℕ} [NeZero m] [NeZero (8*m)]
    (ho : Odd m) (hr : radical m=21) : residueLaw (8*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*21) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  letI : NeZero (8*(excess m*21)) := ⟨by rw [hprod]; exact NeZero.ne (8*m)⟩
  have hcover : ∀ r : ℕ,Nat.Prime r → r∣excess m*21 → r∣21 := by
    intro r hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*n) hprod)
    (finiteUniform_compact_root21 (excess m) (excess_odd ho) hcover)
#print axioms data21
#print axioms finiteUniform_compact_root21
#print axioms finiteUniform_eightfold_radical21
end CyclePilotCompactEightfold
