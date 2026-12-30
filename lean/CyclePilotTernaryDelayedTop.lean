import CyclePilotTernaryStrictTop

/-! Top tags with a delayed nonzero ternary sign. The two first-coordinate
singleton fibres furnish nonzero harmonic masks in any odd field. -/
noncomputable section
namespace CyclePilotTuple
open Finset
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem mask_two_singletons {X : Type} [Fintype X] {Y : Type}
    (g : X → Y) (x₀ x₁ : X) (hd : x₀ ≠ x₁)
    (h₀ : ∀ x,g x=g x₀ → x=x₀)
    (h₁ : ∀ x,g x=g x₁ → x=x₁)
    (K : Type) [Field K] (c : K) (hc0 : c≠0) (hc1 : c≠1) :
    ∃ D : X→K, (∀ x,D x≠0) ∧ (∑ x,D x)=0 ∧
      ∀ x y,g x=g y → D x=D y := by
  classical
  obtain ⟨d,hdn,hds⟩ := CyclePilotHarmonicMask.nonzeroSum 0 c hc0 hc1 (2-(Fintype.card X:K))
  have hs : d 0+d 1=2-(Fintype.card X:K) := by
    simpa [Fin.sum_univ_two] using hds
  let D : X→K := fun x=>1+(if x=x₀ then d 0-1 else 0)+(if x=x₁ then d 1-1 else 0)
  refine ⟨D,?_,?_,?_⟩
  · intro x
    by_cases h0 : x=x₀
    · subst x
      simpa [D,hd,add_sub_cancel_left] using hdn 0
    · by_cases h1 : x=x₁
      · subst x
        simpa [D,hd.symm,add_sub_cancel_left] using hdn 1
      · simp [D,h0,h1]
  · dsimp [D]
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    simp only [sum_ite_eq',mem_univ,ite_true]
    linear_combination hs
  · intro x y he
    have a : x=x₀ ↔ y=x₀ := ⟨fun hx=>h₀ y (he.symm.trans (congrArg g hx)),
      fun hy=>h₀ x (he.trans (congrArg g hy))⟩
    have b : x=x₁ ↔ y=x₁ := ⟨fun hx=>h₁ y (he.symm.trans (congrArg g hx)),
      fun hy=>h₁ x (he.trans (congrArg g hy))⟩
    simp only [D,a,b]

theorem top_delayed (r m : PrimeNat) (hr7 : 7≤r.val)
    (hmr : m.val<r.val) (hgap : (r.val+1)/2<m.val) :
    ∃ (g : ZMod r.val→ZMod m.val) (v : ZMod r.val→ZMod 3),
      (∑ x,g x)=0 ∧ (∑ x,v x)=0 ∧ (∀ x,v x≠0) ∧
      (Function.Injective (fun x=>(g x,v x))) ∧
      ∀ (K : Type) [Field K] (c : K), c≠0 → c≠1 →
      ∃ D : ZMod r.val→K, (∀ x,D x≠0) ∧ (∑ x,D x)=0 ∧
        ∀ x y,g x=g y → D x=D y := by
  classical
  obtain ⟨h,hh⟩ := r.property.odd_of_ne_two (by omega)
  have hh3 : 3≤h := by omega
  let S := Fin (h+2) ⊕ Fin (h-1)
  have hcard : Fintype.card (ZMod r.val) = Fintype.card S := by
    simp [S,ZMod.card,Fintype.card_sum]
    omega
  let e : ZMod r.val ≃ S := Fintype.equivOfCardEq hcard
  let raw : S→ℕ := Sum.elim (fun i=>i.val) (fun i=>i.val+3)
  have hraw (x : S) : raw x<m.val := by
    cases x with
    | inl a => dsimp [raw]; have := a.isLt; omega
    | inr b => dsimp [raw]; have := b.isLt; omega
  let w : S→ZMod 3 := Sum.elim (fun _=>1) (fun _=>-1)
  let g₀ : ZMod r.val→ZMod m.val := fun x=>raw (e x)
  let v : ZMod r.val→ZMod 3 := fun x=>w (e x)
  have hunit : (r.val:ZMod m.val)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff r.val m.val).1 he
    rcases (Nat.dvd_prime r.property).1 hd with he|he
    · exact m.property.ne_one he
    · omega
  let c₀ := (∑ x,g₀ x)/(r.val:ZMod m.val)
  let g : ZMod r.val→ZMod m.val := fun x=>g₀ x-c₀
  have hgraw {x y : ZMod r.val} (he : g x=g y) : raw (e x)=raw (e y) := by
    have he' : g₀ x=g₀ y := sub_left_inj.mp he
    have hv := congrArg ZMod.val he'
    simpa [g₀,ZMod.val_natCast,Nat.mod_eq_of_lt (hraw (e x)),Nat.mod_eq_of_lt (hraw (e y))] using hv
  have hvne (x : ZMod r.val) : v x≠0 := by
    dsimp [v]
    cases e x <;> simp [w]
  refine ⟨g,v,?_,?_,hvne,?_,?_⟩
  · dsimp [g]
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    dsimp [c₀]
    field_simp <;> ring
  · change (∑ x,w (e x))=0
    rw [Equiv.sum_comp e,Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hn' : h+2=(h-1)+3 := by omega
    rw [hn',Nat.cast_add]
    ring_nf
    decide
  · intro x y he
    have hg := hgraw (congrArg Prod.fst he)
    have hv := congrArg Prod.snd he
    apply e.injective
    change w (e x)=w (e y) at hv
    rcases hx : e x with a|a <;> rcases hy : e y with b|b
    · rw [hx,hy] at hg
      exact congrArg Sum.inl (Fin.ext hg)
    · rw [hx,hy] at hv
      exact False.elim ((by decide : (1:ZMod 3) ≠ -1) hv)
    · rw [hx,hy] at hv
      exact False.elim ((by decide : (-1:ZMod 3) ≠ 1) hv)
    · rw [hx,hy] at hg
      have hab : a.val=b.val := by dsimp [raw] at hg; omega
      exact congrArg Sum.inr (Fin.ext hab)
  · intro K _ c hc0 hc1
    let a₀ : S := Sum.inl ⟨0,by omega⟩
    let a₁ : S := Sum.inl ⟨1,by omega⟩
    let x₀ := e.symm a₀
    let x₁ := e.symm a₁
    have hd : x₀≠x₁ := by
      intro he
      have he' := e.symm.injective he
      have hfin := Sum.inl.inj he'
      have hval := congrArg Fin.val hfin
      exact (by decide : (0:ℕ)≠1) hval
    have singleton (i : Fin (h+2)) (hi : i.val<3)
        (x : ZMod r.val) (he : g x=g (e.symm (Sum.inl i))) : x=e.symm (Sum.inl i) := by
      have hv := hgraw he
      rw [e.apply_symm_apply] at hv
      apply e.injective
      rw [e.apply_symm_apply]
      rcases hx : e x with a|a
      · rw [hx] at hv
        exact congrArg Sum.inl (Fin.ext hv)
      · rw [hx] at hv
        dsimp [raw] at hv
        omega
    exact mask_two_singletons g x₀ x₁ hd
      (fun x he=>singleton ⟨0,by omega⟩ (by change (0:ℕ)<3; decide) x he)
      (fun x he=>singleton ⟨1,by omega⟩ (by change (1:ℕ)<3; decide) x he)
      K c hc0 hc1

#print axioms top_delayed
end CyclePilotTuple
