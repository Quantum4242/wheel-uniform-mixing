import CyclePilotFourfoldMixedReadout

/-! Given a signed compressed squarefree cosine root label and two
antisymmetric full-root labels, construct the entire arbitrary-exponent
fourfold cycle UAM certificate. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotFourfoldSectorUAM
open CyclePilotResidueBlock CyclePilotEvenRoot CyclePilotRadical CyclePilotProductCharacters AddChar
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] [NeZero (4*(M*N))]

theorem finiteUniform_fourfold_root
    (hN : 3≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    {F S : Type*} [Fintype F] [Fintype S] [AddCommGroup F] [AddCommGroup S]
    (hFc : 1<Fintype.card F) (hFn : Fintype.card F<2*N-1) (hSc : Fintype.card S=N)
    (χ : F→AddChar F Circle) (ψ : S→AddChar S Circle)
    (hχs : ∀ a x,χ a x=χ x a) (hψs : ∀ a x,ψ a x=ψ x a)
    (hχp : ∀ x:F,x≠0 → ∃ a,χ a x≠1) (hψp : ∀ x:S,x≠0 → ∃ a,ψ a x≠1)
    (G U : ZMod N→F) (V : ZMod N→S)
    (hGr : ∀ a,G (-a)=G a)
    (hGneg : ∀ a c,G a≠ -G c)
    (hGi : ∀ a c,G a=G c → c=a ∨ c= -a)
    (hUr : ∀ a,U (-a)=-U a) (hUi : Function.Injective U)
    (hVr : ∀ a,V (-a)=-V a) (hVi : Function.Injective V) (hV0 : V 0=0)
    (hGf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hUf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,U (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hVf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,V (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    residueLaw (4*(M*N)) := by
  classical
  obtain ⟨b,hb⟩ := hoM
  have hM : M=2*b+1 := by omega
  have hoM : Odd M := ⟨b,hb⟩
  have hM0 : 0<M := by omega
  have hm : 3≤M*N := hN.trans (Nat.le_mul_of_pos_left N hM0)
  let v := rootModMask (N:=N) M
  have hur : ∀ a,IsUnit (v a) := rootModMask_unit M hoM
  have hvr : ∀ a,v (-a)=v a := rootModMask_reflect M
  have hvf : ∀ p : ℕ,Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := rootModMask_fibre M hoN hsq
  let F0 : ZMod (M*N)→F×ZMod M := residueLabel b G U v
  let S0 : ZMod (M*N)→S×ZMod M := sineResidue b V v
  have hS0z : S0 0=0 := sineResidue_zero b V v hV0
  have hS0i : Function.Injective S0 := sineResidue_injective b V v hVi hur
  have hF0c : 1<Fintype.card (F×ZMod M) := by
    rw [Fintype.card_prod,ZMod.card]
    exact hFc.trans_le (Nat.le_mul_of_pos_right _ hM0)
  have hS0c : 1<Fintype.card (S×ZMod M) := by
    rw [Fintype.card_prod,ZMod.card,hSc,Nat.mul_comm]
    omega
  have hF0m : Fintype.card (F×ZMod M)<2*(M*N)-1 := by
    rw [Fintype.card_prod,ZMod.card]
    have h : Fintype.card F+2≤2*N := by omega
    have hh := Nat.mul_le_mul_right M h
    rw [Nat.add_mul,show 2*N*M=2*(M*N) by ring] at hh
    omega
  have hS0m : Fintype.card (S×ZMod M)<2*(M*N)-1 := by
    rw [Fintype.card_prod,ZMod.card,hSc,Nat.mul_comm]
    omega
  exact finiteUniform_fourfold_sizes hm (hoM.mul hoN) hF0c hS0c hF0m hS0m
    (prodChar χ (cyclicChar M)) (prodChar ψ (cyclicChar M))
    (prodChar_sym χ _ hχs (cyclicChar_sym M)) (prodChar_sym ψ _ hψs (cyclicChar_sym M))
    (prodChar_sep χ _ hχs (cyclicChar_sym M) hχp (cyclicChar_sep M))
    (prodChar_sep ψ _ hψs (cyclicChar_sym M) hψp (cyclicChar_sep M))
    F0 S0
    (residueLabel_reflect b hM G U v hGr)
    (sineResidue_reflect b hM V v hVr hvr)
    (residueLabel_nonzero_signed b hM G U v hGr hGneg hUi hUr hur hvr)
    (fun c=>⟨fun h=>hS0i (h.trans hS0z.symm),fun h=>h ▸ hS0z⟩)
    (residueLabel_signed_separates b hM G U v hGr hGneg hGi hUi hUr hur hvr)
    hS0i
    (fun p hp hd a=>residueLabel_fibre_zero b G U v p (hcover p hp hd)
      (hGf p hp (hcover p hp hd)) (hUf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a)
    (fun p hp hd a=>sineResidue_fibre b V v p (hcover p hp hd)
      (hVf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a)

#print axioms finiteUniform_fourfold_root
end CyclePilotFourfoldSectorUAM

