import CyclePilotFourfoldMixedLift

/-! The only mixed squarefree root with largest odd prime five.
Tables are exact finite reflection labels; all fibres and injectivity
are validated by ordinary kernel decide. -/
open scoped BigOperators
namespace CyclePilotSmallSigned
open CyclePilotRadical CyclePilotFourfoldSectorUAM CyclePilotProductCharacters

abbrev F := ZMod 3×ZMod 9
abbrev S := ZMod 3×ZMod 5

def G15 (a : ZMod 15) : F := (![(0,7),(1,7),(2,6),(0,6),(2,7),(0,1),(0,4),(1,6),(1,6),(0,4),(0,1),(2,7),(0,6),(2,6),(1,7)] : Fin 15→F) ⟨a.val,ZMod.val_lt a⟩
def U15 (a : ZMod 15) : F := (![(0,0),(2,1),(1,2),(0,4),(2,8),(2,0),(0,7),(2,2),(1,7),(0,2),(1,0),(1,1),(0,5),(2,7),(1,8)] : Fin 15→F) ⟨a.val,ZMod.val_lt a⟩
def V15 (a : ZMod 15) : S := (![(0,0),(2,1),(1,2),(0,4),(2,4),(2,0),(0,3),(2,2),(1,3),(0,2),(1,0),(1,1),(0,1),(2,3),(1,4)] : Fin 15→S) ⟨a.val,ZMod.val_lt a⟩

theorem G15_reflect : ∀ a,G15 (-a)=G15 a := by decide
theorem G15_neg : ∀ a c,G15 a≠ -G15 c := by decide
theorem G15_sep : ∀ a c,G15 a=G15 c → c=a ∨ c= -a := by decide
theorem U15_reflect : ∀ a,U15 (-a)=-U15 a := by decide
theorem U15_inj : Function.Injective U15 := by decide
theorem V15_reflect : ∀ a,V15 (-a)=-V15 a := by decide
theorem V15_inj : Function.Injective V15 := by decide
theorem V15_zero : V15 0=0 := by decide

theorem fibre15 {C : Type*} [AddCommMonoid C] (g : ZMod 15→C)
    (h3 : ∀ a:ZMod 15,∑ l : Fin 3,g (a+(l:ℕ) • (5:ZMod 15))=0)
    (h5 : ∀ a:ZMod 15,∑ l : Fin 5,g (a+(l:ℕ) • (3:ZMod 15))=0)
    (p : ℕ) (hp : Nat.Prime p) (hd : p∣15) (a : ZMod 15) :
    ∑ l : Fin p,g (a+(l:ℕ) • ((15/p:ℕ):ZMod 15))=0 := by
  have he : p∣3*5 := hd
  rcases hp.dvd_mul.mp he with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
    subst p
    exact h3 a
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    subst p
    exact h5 a

theorem G15_fibre : ∀ p : ℕ,Nat.Prime p → p∣15 → ∀ a : ZMod 15,
    ∑ l : Fin p,G15 (a+(l:ℕ) • ((15/p:ℕ):ZMod 15))=0 :=
  fibre15 G15 (by decide) (by decide)
theorem U15_fibre : ∀ p : ℕ,Nat.Prime p → p∣15 → ∀ a : ZMod 15,
    ∑ l : Fin p,U15 (a+(l:ℕ) • ((15/p:ℕ):ZMod 15))=0 :=
  fibre15 U15 (by decide) (by decide)
theorem V15_fibre : ∀ p : ℕ,Nat.Prime p → p∣15 → ∀ a : ZMod 15,
    ∑ l : Fin p,V15 (a+(l:ℕ) • ((15/p:ℕ):ZMod 15))=0 :=
  fibre15 V15 (by decide) (by decide)

theorem finiteUniform_fourfold_root15 (M : ℕ) [NeZero M] [NeZero (M*15)] [NeZero (4*(M*15))]
    (hoM : Odd M) (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*15 → p∣15) :
    residueLaw (4*(M*15)) := by
  classical
  exact finiteUniform_fourfold_root (N:=15) (M:=M) (by decide) (by decide) (by
      change Squarefree (3*5)
      rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 5)]
      exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩) hoM hcover
    (by decide : 1<Fintype.card F) (by decide : Fintype.card F<2*15-1) (by decide : Fintype.card S=15)
    (prodChar (cyclicChar 3) (cyclicChar 9)) (prodChar (cyclicChar 3) (cyclicChar 5))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 9))
    (prodChar_sym _ _ (cyclicChar_sym 3) (cyclicChar_sym 5))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 9) (cyclicChar_sep 3) (cyclicChar_sep 9))
    (prodChar_sep _ _ (cyclicChar_sym 3) (cyclicChar_sym 5) (cyclicChar_sep 3) (cyclicChar_sep 5))
    G15 U15 V15 G15_reflect G15_neg G15_sep U15_reflect U15_inj V15_reflect V15_inj V15_zero
    G15_fibre U15_fibre V15_fibre

#print axioms G15_fibre
#print axioms U15_fibre
#print axioms V15_fibre
#print axioms finiteUniform_fourfold_root15
end CyclePilotSmallSigned

