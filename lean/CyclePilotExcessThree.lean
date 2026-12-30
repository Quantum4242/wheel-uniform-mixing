import CyclePilotCanonicalRadicalLift

/-! Strict compressed central and noncentral labels for excess exactly three.
Reuses actual residue-block arithmetic and the RealIff soundness criterion. -/
noncomputable section
open scoped BigOperators
namespace CyclePilotResidueBlock
open Finset CyclePilotAxis CyclePilotProjection CyclePilotRadical
variable {N : ℕ} [NeZero N] [NeZero (3*N)]
variable {F : Type*} [AddCommGroup F]

theorem lowLabel_three_separates
    (G : ZMod N→F) (J : ZMod N→F×ZMod 3)
    (hG : ∀ a c,G a=G c → c=a ∨ c= -a)
    (hJ : Function.Injective J) (hu : ∀ a,(J a).2≠0)
    (r s : Fin 3) (a c : ZMod N) (hr : r.val≤1) (ht : s.val≤1)
    (he : lowLabel G (fun a=>(J a).1) (fun a=>(J a).2) r a =
      lowLabel G (fun a=>(J a).1) (fun a=>(J a).2) s c) :
    blockEquiv 3 N (s,c)=blockEquiv 3 N (r,a) ∨
      blockEquiv 3 N (s,c)= -blockEquiv 3 N (r,a) := by
  by_cases hr0 : r.val=0 <;> by_cases hs0 : s.val=0
  · have hh := congrArg Prod.fst he
    simp [lowLabel,hr0,hs0] at hh
    have hsr : s=r := Fin.ext (hs0.trans hr0.symm)
    subst s
    rcases hG a c hh with h|h
    · subst c; exact Or.inl rfl
    · right
      subst c
      rw [blockEquiv_apply,blockEquiv_apply]
      simp [hr0,embed_neg]
  · have hs1 : s.val=1 := by omega
    have hh := congrArg Prod.snd he
    simp [lowLabel,hr0,hs0,hs1] at hh
    exact False.elim (hu c hh.symm)
  · have hr1 : r.val=1 := by omega
    have hh := congrArg Prod.snd he
    simp [lowLabel,hr0,hs0,hr1] at hh
    exact False.elim (hu a hh)
  · have hr1 : r.val=1 := by omega
    have hs1 : s.val=1 := by omega
    have hsr : s=r := Fin.ext (hs1.trans hr1.symm)
    have hh : J a=J c := by simpa [lowLabel,hr0,hs0,hr1,hs1] using he
    have hac := hJ hh
    subst c
    subst s
    exact Or.inl rfl

theorem residueLabel_three_separates (G : ZMod N→F) (J : ZMod N→F×ZMod 3)
    (hs : ∀ a,G (-a)=G a)
    (hG : ∀ a c,G a=G c → c=a ∨ c= -a)
    (hJ : Function.Injective J) (hu : ∀ a,(J a).2≠0)
    (x y : ZMod (3*N))
    (he : residueLabel 1 G (fun a=>(J a).1) (fun a=>(J a).2) x =
      residueLabel 1 G (fun a=>(J a).1) (fun a=>(J a).2) y) :
    y=x ∨ y= -x := by
  obtain ⟨r,a,hr,hx,hxr⟩ := residueLabel_canonical 1 (by decide : 3=2*1+1)
    G (fun a=>(J a).1) (fun a=>(J a).2) hs x
  obtain ⟨s,c,ht,hy,hys⟩ := residueLabel_canonical 1 (by decide : 3=2*1+1)
    G (fun a=>(J a).1) (fun a=>(J a).2) hs y
  have hh := lowLabel_three_separates G J hG hJ hu r s a c hr ht
    (hxr.symm.trans (he.trans hys))
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hh with hh|hh <;>
    rw [hx,hy] at hh
  all_goals first | exact Or.inl hh | exact Or.inr hh |
    exact Or.inl (neg_injective hh) | exact Or.inr (neg_injective (by simpa using hh)) |
    exact Or.inl (by simpa using congrArg Neg.neg hh) |
    exact Or.inr (by simpa using congrArg Neg.neg hh) | simp_all

/-- The full central/paired-block decoder, with arbitrary joint injection J.
There is no requirement that fst ∘ J be injective. -/
theorem finiteUniform_excess_three [Fintype F] [DecidableEq F]
    (hN : 1<N) (ho : Odd N) (h3 : 3∣N)
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<N)
    (G : ZMod N→F) (J : ZMod N→F×ZMod 3)
    (hs : ∀ a,G (-a)=G a)
    (hGinj : ∀ a c,G a=G c → c=a ∨ c= -a)
    (hJinj : Function.Injective J) (hu : ∀ a,(J a).2≠0)
    (hG : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hJ : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,J (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    residueLaw (3*N) := by
  classical
  have hn : 3≤3*N := by omega
  have hon : Odd (3*N) := (by decide : Odd 3).mul ho
  let g : ZMod (3*N) → F×ZMod 3 := residueLabel 1 G (fun a=>(J a).1) (fun a=>(J a).2)
  have hr (a : ZMod (3*N)→ℤ) (ha : ∑ j,(a j:ℂ)*CyclePilotFourier.eigenvalue j=0) :
      pair a g=0 := by
    apply real_relation_all_orders (by omega) a g ha
    · exact residueLabel_reflect 1 (by decide) G _ _ hs
    · intro p hp hd j
      have hd' : p∣N := by
        rcases hp.dvd_mul.mp hd with h|h
        · have hp3 : p=3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
          exact hp3.symm ▸ h3
        · exact h
      apply residueLabel_fibre_zero 1 G _ _ p hd' (hG p hp hd') _ _ j
      · intro a
        simpa only [Prod.fst_sum,Prod.fst_zero] using congrArg Prod.fst (hJ p hp hd' a)
      · intro a
        simpa only [Prod.snd_sum,Prod.snd_zero] using congrArg Prod.snd (hJ p hp hd' a)
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero hon j hj)
  have hi (x y : ZMod (3*N)) (h : g x=g y) : y=x ∨ y= -x :=
    residueLabel_three_separates G J hs hGinj hJinj hu x y h
  exact finiteUniform_odd_reflection_label hn hon g hr hi
    (by rw [Fintype.card_prod,ZMod.card]; omega)
    (by rw [Fintype.card_prod,ZMod.card]; omega)


/-- The coordinate-only certificate lifts through the canonical squarefree axes. -/
theorem finiteUniform_excess_three_coordinates [Fintype F] [DecidableEq F]
    (hN : 1<N) (ho : Odd N) (hsq : Squarefree N) (h3 : 3∣N)
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<N)
    (G : (∀ i : PrimeAxis N,ZMod i.val)→F)
    (J : (∀ i : PrimeAxis N,ZMod i.val)→F×ZMod 3)
    (hs : ∀ x,G (fun i=> -x i)=G x)
    (hGinj : ∀ x y,G x=G y → y=x ∨ y=(fun i=> -x i))
    (hJinj : Function.Injective J) (hu : ∀ x,(J x).2≠0)
    (hG : ∀ x i,∑ y : ZMod i.val,G (Function.update x i y)=0)
    (hJ : ∀ x i,∑ y : ZMod i.val,J (Function.update x i y)=0) :
    residueLaw (3*N) := by
  apply finiteUniform_excess_three hN ho h3 hm hmn
    (fun a=>G (primeCoordinates a)) (fun a=>J (primeCoordinates a))
  · intro a
    change G (axisPoint primeAxis_dvd (-a))=G (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg,hs]
  · intro a c h
    exact axis_label_reflection_injective primeAxis_dvd hsq primeAxis_cover G hGinj a c h
  · exact hJinj.comp (axisPoint_injective_squarefree primeAxis_dvd hsq primeAxis_cover)
  · intro a
    exact hu _
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) G hG i a
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) J hJ i a

#print axioms finiteUniform_excess_three_coordinates

#print axioms lowLabel_three_separates
#print axioms residueLabel_three_separates
#print axioms finiteUniform_excess_three
end CyclePilotResidueBlock

