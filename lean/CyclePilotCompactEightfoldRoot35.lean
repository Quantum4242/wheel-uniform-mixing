import CyclePilotCompactEightfoldPhysical
/-! Exact compact marked cosine and signed root 35, with kernel-checked tables. -/
open scoped BigOperators
namespace CyclePilotCompactEightfold
open CyclePilotProductCharacters CyclePilotRadical
abbrev F35 := ZMod 5×ZMod 7
def C35 (a : ZMod 35) : F35×ZMod 3 :=
  (![((4,2),2),((0,0),2),((1,3),1),((2,6),1),((4,0),1),((0,2),2),((4,3),2),((3,5),1),((4,0),2),((2,4),1),((2,5),2),((1,1),1),((3,0),1),((1,5),2),((0,1),1),((1,6),1),((4,5),1),((1,2),1),((1,2),1),((4,5),1),((1,6),1),((0,1),1),((1,5),2),((3,0),1),((1,1),1),((2,5),2),((2,4),1),((4,0),2),((3,5),1),((4,3),2),((0,2),2),((4,0),1),((2,6),1),((1,3),1),((0,0),2)] : Fin 35→F35×ZMod 3) ⟨a.val,ZMod.val_lt a⟩
def V35 (a : ZMod 35) : F35 :=
  (![(0,0),(3,0),(2,5),(4,3),(2,6),(4,2),(4,0),(1,1),(2,2),(4,4),(0,2),(2,3),(0,6),(2,4),(1,6),(1,2),(3,6),(0,4),(0,3),(2,1),(4,5),(4,1),(3,3),(0,1),(3,4),(0,5),(1,3),(3,5),(4,6),(1,0),(1,5),(3,1),(1,4),(3,2),(2,0)] : Fin 35→F35) ⟨a.val,ZMod.val_lt a⟩
theorem fibre35 {C : Type*} [AddCommMonoid C] (g : ZMod 35→C)
    (h1 : ∀ a:ZMod 35,∑ l : Fin 5,g (a+(l:ℕ) • (7:ZMod 35))=0)
    (h2 : ∀ a:ZMod 35,∑ l : Fin 7,g (a+(l:ℕ) • (5:ZMod 35))=0)
    (r : ℕ) (hr : Nat.Prime r) (hd : r∣35) (a : ZMod 35) :
    ∑ l : Fin r,g (a+(l:ℕ) • ((35/r:ℕ):ZMod 35))=0 := by
  have he : r∣5*7 := hd
  rcases hr.dvd_mul.mp he with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h
    subst r
    exact h1 a
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp h
    subst r
    exact h2 a
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V35_reflect : ∀ a,V35 (-a)=-V35 a := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V35_inj : Function.Injective V35 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V35_fibre : ∀ p : ℕ,Nat.Prime p → p∣35 → ∀ a : ZMod 35,
    ∑ l : Fin p,V35 (a+(l:ℕ) • ((35/p:ℕ):ZMod 35))=0 :=
  fibre35 V35 (by decide) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def data35 : RootData 35 F35 F35 where
  C := C35
  U := V35
  V := V35
  Cr := by decide
  Ce := by decide
  Cn := by decide
  Cm := by decide
  Ur := V35_reflect
  Ui := V35_inj
  U0 := by decide
  Vr := V35_reflect
  Vi := V35_inj
  Cf := fibre35 C35 (by decide) (by decide)
  Uf := V35_fibre
  Vf := V35_fibre
theorem finiteUniform_compact_root35 (M : ℕ) [NeZero M] [NeZero (M*35)] [NeZero (8*(M*35))]
    (hoM : Odd M) (hcover : ∀ r : ℕ,Nat.Prime r → r∣M*35 → r∣35) :
    residueLaw (8*(M*35)) := by
  classical
  exact finiteUniform_compact_root (M:=M) (N:=35) data35 (by decide) (by decide)
    (by change Squarefree (5*7); rw [Nat.squarefree_mul (by decide : Nat.Coprime 5 7)];
        exact ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    hoM hcover (by decide) (by decide) (by decide)
    (prodChar (cyclicChar 5) (cyclicChar 7)) (prodChar (cyclicChar 5) (cyclicChar 7))
    (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7))
    (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7))
    (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7))
    (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7))
theorem finiteUniform_eightfold_radical35 {m : ℕ} [NeZero m] [NeZero (8*m)]
    (ho : Odd m) (hr : radical m=35) : residueLaw (8*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*35) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  letI : NeZero (8*(excess m*35)) := ⟨by rw [hprod]; exact NeZero.ne (8*m)⟩
  have hcover : ∀ r : ℕ,Nat.Prime r → r∣excess m*35 → r∣35 := by
    intro r hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*n) hprod)
    (finiteUniform_compact_root35 (excess m) (excess_odd ho) hcover)
#print axioms data35
#print axioms finiteUniform_compact_root35
#print axioms finiteUniform_eightfold_radical35
end CyclePilotCompactEightfold
