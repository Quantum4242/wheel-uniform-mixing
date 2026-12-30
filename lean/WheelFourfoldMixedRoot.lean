import WheelFourfoldPrimePower
import CyclePilotFourfoldMixedLift

open scoped BigOperators
noncomputable section
namespace WheelFourfoldMixedRoot
open WheelOddFamilies WheelFourfoldPrimePower CyclePilotFourfoldSectorUAM CyclePilotResidueBlock CyclePilotEvenRoot CyclePilotRadical CyclePilotProductCharacters AddChar
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] [NeZero (4*(M*N))]

theorem root_late
    (hN : 7≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    {F S : Type} [Fintype F] [Fintype S] [AddCommGroup F] [AddCommGroup S] [DecidableEq F] [DecidableEq S]
    (hFc : 1<Fintype.card F) (hFn : Fintype.card F<2*N-2) (hFo:Odd (Fintype.card F)) (hSc : Fintype.card S=N)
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
    ∀ B0:ℝ,0≤B0→lateLaw (4*(M*N)) B0 := by
  intro B0 hB0
  classical
  obtain ⟨b,hb⟩ := hoM
  have hM : M=2*b+1 := by omega
  have hoM : Odd M := ⟨b,hb⟩
  have hM0 : 0<M := by omega
  have hm : 7≤M*N := hN.trans (Nat.le_mul_of_pos_left N hM0)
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
  have hF0m : Fintype.card (F×ZMod M)<2*(M*N)-2 := by
    rw [Fintype.card_prod,ZMod.card]
    have h : Fintype.card F+3≤2*N := by omega
    have hh := Nat.mul_le_mul_right M h
    rw [Nat.add_mul,show 2*N*M=2*(M*N) by ring] at hh
    omega
  have hS0m : Fintype.card (S×ZMod M)<2*(M*N)-2 := by
    rw [Fintype.card_prod,ZMod.card,hSc,Nat.mul_comm]
    omega
  have hFo' : Odd (Fintype.card (F×ZMod M)) := by rw [Fintype.card_prod,ZMod.card]; exact hFo.mul hoM
  have hSo' : Odd (Fintype.card (S×ZMod M)) := by rw [Fintype.card_prod,ZMod.card,hSc]; exact hoN.mul hoM
  exact sector (M*N) hm (hoM.mul hoN) hF0c hS0c hF0m hS0m hFo' hSo'
    F0 S0
    (residueLabel_reflect b hM G U v hGr)
    (sineResidue_reflect b hM V v hVr hvr)
    (residueLabel_nonzero_signed b hM G U v hGr hGneg hUi hUr hur hvr)
    (fun c=>⟨fun h=>hS0i (h.trans hS0z.symm),fun h=>h ▸ hS0z⟩)
    (residueLabel_signed_separates b hM G U v hGr hGneg hGi hUi hUr hur hvr)
    hS0i
    (fun p hp hd a=>by
      rw [fibre_four_reindex_general hp hd (hoM.mul hoN)]
      exact residueLabel_fibre_zero b G U v p (hcover p hp hd)
        (hGf p hp (hcover p hp hd)) (hUf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a)
    (fun p hp hd a=>by
      rw [fibre_four_reindex_general hp hd (hoM.mul hoN)]
      exact sineResidue_fibre b V v p (hcover p hp hd)
        (hVf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) a) B0 hB0

#print axioms root_late
end WheelFourfoldMixedRoot
