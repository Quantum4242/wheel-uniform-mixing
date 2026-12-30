import CyclePilotCompactEightfoldLift
import CyclePilotDyadicMixedPhysicalUAM

/-! Three quarter rows of C8m and actual physical correlated synthesis. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotCompactEightfold
open CyclePilotDyadicMixedPhysical CyclePilotResidueBlock CyclePilotProductCharacters CyclePilotRadical AddChar
variable {m : ℕ} [NeZero m] {E O : Type*} [AddCommGroup E] [AddCommGroup O]

def rowAt (R : RowData m E O) (i : ℕ) (c : ZMod m) : E×O :=
  if i=0 then (R.C c,0) else if i=1 then (0,R.U c) else (R.S c,0)

theorem rowAt_zero (R : RowData m E O) (i : ℕ) (hi : i≤2) (c : ZMod m) :
    rowAt R i c=0 ↔ i=2 ∧ c=0 := by
  interval_cases i
  · simp [rowAt,R.C0,Prod.ext_iff]
  · simp [rowAt,R.U0,Prod.ext_iff]
  · constructor
    · intro h
      have hz : R.S c=0 := by simpa [rowAt] using congrArg Prod.fst h
      exact ⟨rfl,R.Si (hz.trans R.S0.symm)⟩
    · rintro ⟨_,rfl⟩
      simp [rowAt,R.S0]

theorem rowAt_eq (R : RowData m E O) (i j : ℕ) (hi : i≤2) (hj : j≤2) (hp : i%2=j%2)
    (c d : ZMod m) (he : rowAt R i c=rowAt R j d) :
    i=j ∧ (c=d ∨ (i=0 ∧ c=-d)) := by
  interval_cases i <;> interval_cases j <;> norm_num at hp
  · have hh := R.Ce c d (by simpa [rowAt] using congrArg Prod.fst he)
    exact ⟨rfl,hh.elim Or.inl (fun h=>Or.inr ⟨rfl,h⟩)⟩
  · exact False.elim (R.CS c d (by simpa [rowAt] using congrArg Prod.fst he))
  · exact ⟨rfl,Or.inl (R.Ui (by simpa [rowAt] using congrArg Prod.snd he))⟩
  · exact False.elim (R.CS d c (by simpa [rowAt] using congrArg Prod.fst he.symm))
  · exact ⟨rfl,Or.inl (R.Si (by simpa [rowAt] using congrArg Prod.fst he))⟩

theorem rowAt_neg (R : RowData m E O) (i j : ℕ) (hi : i≤2) (hj : j≤2) (hp : i%2=j%2)
    (c d : ZMod m) (he : rowAt R i c= -rowAt R j d) :
    i=j ∧ i=2 ∧ c=-d := by
  interval_cases i <;> interval_cases j <;> norm_num at hp
  · exact False.elim (R.Cn c d (by simpa [rowAt] using congrArg Prod.fst he))
  · exact False.elim (R.CSn c d (by simpa [rowAt] using congrArg Prod.fst he))
  · exact False.elim (R.Un c d (by simpa [rowAt] using congrArg Prod.snd he))
  · exact False.elim (R.CSn d c (by simpa [rowAt] using congrArg Neg.neg (congrArg Prod.fst he.symm)))
  · exact ⟨rfl,rfl,R.Si (by rw [R.Sr]; simpa [rowAt] using congrArg Prod.fst he)⟩

theorem rowAt_fibre (R : RowData m E O) (i : ℕ) (hi : i≤2)
    (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (c : ZMod m) :
    ∑ l : Fin p,rowAt R i (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0 := by
  interval_cases i <;> apply Prod.ext <;>
    simp [rowAt,Prod.fst_sum,Prod.snd_sum]
  all_goals first | simpa [nsmul_eq_mul] using R.Cf p hp hd c | simpa [nsmul_eq_mul] using R.Sf p hp hd c | simpa [nsmul_eq_mul] using R.Uf p hp hd c

theorem rowAt_reflected_fibre (R : RowData m E O) (i : ℕ) (hi : i≤2)
    (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (c : ZMod m) :
    ∑ l : Fin p,rowAt R i (-(c+(l:ℕ) • ((m/p:ℕ):ZMod m)))=0 := by
  have h (l : Fin p) : -(c+(l:ℕ) • ((m/p:ℕ):ZMod m))=(-c)-(l:ℕ) • ((m/p:ℕ):ZMod m) := by abel
  simp_rw [h]
  exact neg_shift_fibre_zero p _ (rowAt R i) (rowAt_fibre R i hi p hp hd) (-c)

def pack (R : RowData m E O) : Pack 0 m E O where
  f := rowAt R
  cosine := fun a=>by simp [rowAt,R.Cr]
  sine := fun a=>by simp [rowAt,R.Sr]
  zero_iff := rowAt_zero R
  eq := rowAt_eq R
  neg_eq := rowAt_neg R
  sector := by
    intro i hi c
    have hi' : i≤2 := by simpa using hi
    interval_cases i <;> simp [rowAt]
  fibre := rowAt_fibre R
  fibre_reflected := rowAt_reflected_fibre R

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] [NeZero (8*(M*N))]
variable {F S : Type*} [AddCommGroup F] [AddCommGroup S] [Fintype F] [Fintype S]

/-- Complete actual C8 exponent lift once the compact squarefree root
has been constructed; no further spectral/physical conditions. -/
theorem finiteUniform_compact_root (R : RootData N F S)
    (hN : 3≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (hF : 3*Fintype.card F≤4*N-2) (hF' : 1<Fintype.card F) (hS : Fintype.card S=N)
    (χ : F→AddChar F Circle) (ψ : S→AddChar S Circle)
    (hχs : ∀ a x,χ a x=χ x a) (hψs : ∀ a x,ψ a x=ψ x a)
    (hχp : ∀ x:F,x≠0 → ∃ a,χ a x≠1) (hψp : ∀ x:S,x≠0 → ∃ a,ψ a x≠1) :
    residueLaw (8*(M*N)) := by
  classical
  have hm0 : 0<M := NeZero.pos M
  have hm : 3≤M*N := hN.trans (Nat.le_mul_of_pos_left N hm0)
  let R' := lift (M:=M) R hoN hsq hoM hcover
  let χ3 := cyclicChar 3
  let χM := cyclicChar M
  let χG := prodChar (prodChar χ χ3) χM
  let χH := prodChar (prodChar ψ χM) χ3
  have hχGs := prodChar_sym (prodChar χ χ3) χM (prodChar_sym χ χ3 hχs (cyclicChar_sym 3)) (cyclicChar_sym M)
  have hχHs := prodChar_sym (prodChar ψ χM) χ3 (prodChar_sym ψ χM hψs (cyclicChar_sym M)) (cyclicChar_sym 3)
  have hχGp := prodChar_sep (prodChar χ χ3) χM (prodChar_sym χ χ3 hχs (cyclicChar_sym 3))
    (cyclicChar_sym M) (prodChar_sep χ χ3 hχs (cyclicChar_sym 3) hχp (cyclicChar_sep 3)) (cyclicChar_sep M)
  have hχHp := prodChar_sep (prodChar ψ χM) χ3 (prodChar_sym ψ χM hψs (cyclicChar_sym M))
    (cyclicChar_sym 3) (prodChar_sep ψ χM hψs (cyclicChar_sym M) hψp (cyclicChar_sep M)) (cyclicChar_sep 3)
  have hGc : Fintype.card ((F×ZMod 3)×ZMod M)=3*Fintype.card F*M := by
    simp only [Fintype.card_prod,ZMod.card]
    ring
  have hHc : Fintype.card ((S×ZMod M)×ZMod 3)=3*N*M := by
    simp only [Fintype.card_prod,ZMod.card,hS]
    ring
  have hG1 : 1<Fintype.card ((F×ZMod 3)×ZMod M) := by
    rw [hGc]; nlinarith
  have hH1 : 1<Fintype.card ((S×ZMod M)×ZMod 3) := by
    rw [hHc]; nlinarith
  have hGm : Fintype.card ((F×ZMod 3)×ZMod M)<4*2^0*(M*N)-1 := by
    rw [hGc]
    have hh : (3*Fintype.card F+2)*M≤4*N*M := Nat.mul_le_mul_right M (by omega)
    rw [Nat.add_mul,show 4*N*M=4*(M*N) by ring] at hh
    simp
    omega
  have hHm : Fintype.card ((S×ZMod M)×ZMod 3)<4*2^0*(M*N)-1 := by
    rw [hHc]
    simp
    have hh : 3*N*M+M*N=4*(M*N) := by ring
    omega
  exact finiteUniform_packed (a:=0) (m₀:=M*N) (hoM.mul hoN) (pack R') χG χH hχGs hχHs hχGp hχHp
    ⟨hG1,hGm⟩ ⟨hH1,hHm⟩

#print axioms pack
#print axioms finiteUniform_compact_root
end CyclePilotCompactEightfold

