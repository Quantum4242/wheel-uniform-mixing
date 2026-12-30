import CyclePilotResidueLabel

open scoped BigOperators
namespace CyclePilotResidueBlock
open Finset CyclePilotAxis CyclePilotProjection
variable {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L] [NeZero (M*N)]
variable {F : Type*} [AddCommGroup F]

/-- A full negative-step fibre sum is a reindexing of a translated
positive-step fibre. No division or order assumption is required. -/
theorem neg_shift_fibre_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : ℕ) (s : A) (f : A→B)
    (hf : ∀ a, ∑ l : Fin p, f (a+(l:ℕ) • s)=0) (a : A) :
    ∑ l : Fin p, f (a-(l:ℕ) • s)=0 := by
  let e : Fin p ≃ Fin p := Fin.revPerm
  calc
    _ = ∑ l : Fin p, f (a-(e l:ℕ) • s) := (e.sum_comp _).symm
    _ = ∑ l : Fin p, f ((a-(p-1) • s)+(l:ℕ) • s) := by
      apply sum_congr rfl
      intro l hl
      have he : (e l:ℕ)+(l:ℕ)=p-1 := by
        change (Fin.rev l:ℕ)+(l:ℕ)=p-1
        rw [Fin.val_rev]
        omega
      have hh : (e l:ℕ) • s+(l:ℕ) • s=(p-1) • s := by rw [← add_nsmul,he]
      rw [← hh]
      congr 1
      abel
    _ = 0 := hf _

theorem lowLabel_fibre_zero (G H : ZMod N→F) (v : ZMod N→ZMod L)
    (p : ℕ) (s : ZMod N)
    (hG : ∀ a, ∑ l : Fin p, G (a+(l:ℕ) • s)=0)
    (hH : ∀ a, ∑ l : Fin p, H (a+(l:ℕ) • s)=0)
    (hv : ∀ a, ∑ l : Fin p, v (a+(l:ℕ) • s)=0)
    (r : Fin M) (a : ZMod N) :
    ∑ l : Fin p, lowLabel G H v r (a+(l:ℕ) • s)=0 := by
  by_cases hr : r.val=0
  · apply Prod.ext
    · simp only [Prod.fst_sum,lowLabel,ite_eq_left hr,Prod.fst_zero,hG]
    · simp only [Prod.snd_sum,lowLabel,ite_eq_left hr,Prod.snd_zero,sum_const_zero]
  · apply Prod.ext
    · simp only [Prod.fst_sum,lowLabel,ite_eq_right hr,Prod.fst_zero,hH]
    · simp only [Prod.snd_sum,lowLabel,ite_eq_right hr,Prod.snd_zero,← mul_sum,hv,mul_zero]

theorem blockLabel_fibre_zero (b : ℕ) (G H : ZMod N→F) (v : ZMod N→ZMod L)
    (p : ℕ) (s : ZMod N)
    (hG : ∀ a, ∑ l : Fin p, G (a+(l:ℕ) • s)=0)
    (hH : ∀ a, ∑ l : Fin p, H (a+(l:ℕ) • s)=0)
    (hv : ∀ a, ∑ l : Fin p, v (a+(l:ℕ) • s)=0)
    (r : Fin M) (a : ZMod N) :
    ∑ l : Fin p, blockLabel b G H v r (a+(l:ℕ) • s)=0 := by
  by_cases hr : r.val≤b
  · simpa only [blockLabel,ite_eq_left hr] using lowLabel_fibre_zero G H v p s hG hH hv r a
  · have hr0 : r.val≠0 := by omega
    have hh (l : Fin p) : mirrorHigh r (a+(l:ℕ) • s)=mirrorHigh r a-(l:ℕ) • s := by
      simp [mirrorHigh,hr0] <;> abel
    simp_rw [blockLabel,ite_eq_right hr,hh]
    exact neg_shift_fibre_zero p s (fun x => lowLabel G H v (mirrorResidue r) x)
      (fun x => lowLabel_fibre_zero G H v p s hG hH hv _ x) _

/-- Actual n=M*N prime-fibre zero from root-order harmonicity. -/
theorem residueLabel_fibre_zero (b : ℕ) (G H : ZMod N→F) (v : ZMod N→ZMod L)
    (p : ℕ) (hp : p∣N)
    (hG : ∀ a, ∑ l : Fin p, G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH : ∀ a, ∑ l : Fin p, H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hv : ∀ a, ∑ l : Fin p, v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (j : ZMod (M*N)) :
    ∑ l : Fin p, residueLabel b G H v (j+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective j
  simp_rw [blockEquiv_prime_shift r a p hp,residueLabel_block]
  exact blockLabel_fibre_zero b G H v p _ hG hH hv r a

/-- Physical odd-order mixed exponent law from root-order harmonic
labels, with a strict auxiliary tag modulus between b and M. -/
theorem finiteUniform_residue_label [Fintype F] [DecidableEq F]
    (hN : 1<N) (ho : Odd N) (b : ℕ) (hM : M=2*b+1) (hM5 : 5≤M)
    (hL : b<L) (hLM : L<M) (hcard : Fintype.card F=N)
    (hcover : ∀ p : ℕ, Nat.Prime p → p∣M*N → p∣N)
    (G H : ZMod N→F) (v : ZMod N→ZMod L)
    (hs : ∀ a, G (-a)=G a)
    (hGinj : ∀ a c, G a=G c → c=a ∨ c= -a) (hHinj : Function.Injective H)
    (hu : ∀ a, IsUnit (v a))
    (hG : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hv : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod (M*N),
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/(M*N:ℕ) := by
  classical
  have hn : 3≤M*N := by nlinarith
  have hom : Odd M := ⟨b,by omega⟩
  let g : ZMod (M*N) → F × ZMod L := residueLabel b G H v
  have hr (a : ZMod (M*N)→ℤ) (ha : ∑ j, (a j:ℂ)*CyclePilotFourier.eigenvalue j=0) :
      pair a g=0 := by
    apply real_relation_all_orders (by omega) a g ha
    · exact residueLabel_reflect b hM G H v hs
    · intro p hp hd j
      have hd' := hcover p hp hd
      exact residueLabel_fibre_zero b G H v p hd' (hG p hp hd') (hH p hp hd') (hv p hp hd') j
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero (hom.mul ho) j hj)
  have hi (x y : ZMod (M*N)) (h : g x=g y) : y=x ∨ y= -x :=
    residueLabel_separates b hM hL G H v hs hGinj hHinj hu x y h
  have hm : 1<Fintype.card (F × ZMod L) := by
    rw [Fintype.card_prod,hcard,ZMod.card]
    have : 0<L := Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hmn : Fintype.card (F × ZMod L)<M*N := by
    rw [Fintype.card_prod,hcard,ZMod.card,Nat.mul_comm M N]
    exact Nat.mul_lt_mul_of_pos_left hLM (by omega)
  exact finiteUniform_odd_reflection_label hn (hom.mul ho) g hr hi hm hmn

#print axioms neg_shift_fibre_zero
#print axioms lowLabel_fibre_zero
#print axioms blockLabel_fibre_zero
#print axioms residueLabel_fibre_zero
#print axioms finiteUniform_residue_label
end CyclePilotResidueBlock

