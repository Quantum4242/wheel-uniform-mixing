import CyclePilotReflectionAxis

/-! Two-axis harmonic half masks, by instantiating the verified generic
new/highest-coordinate extension with actual finite odd fields. -/
noncomputable section
namespace CyclePilotProductMask
open Finset CyclePilotReflectionAxis CyclePilotHarmonicMask CyclePilotTriangular
open scoped Classical
variable {Q R F : Type*} [Field Q] [Field R] [Field F] [Fintype Q] [Fintype R]

/-- An actual finite odd field can be viewed as a center and k+2
reflection pairs, with two nonzero coefficient vectors of prescribed sums. -/
theorem chooseAxis (hchar : ringChar Q ≠ 2) (hcard : 5≤Fintype.card Q)
    (a : F) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ (k : ℕ) (e : Q ≃ Axis (k+2)) (c d : Fin (k+2) → F),
      e 0=none ∧ (∀ x,e (-x)=axisRef (e x)) ∧
      (∑ i,c i = -1) ∧ (∑ i,d i=0) ∧ (∀ i,c i≠0) ∧ (∀ i,d i≠0) := by
  classical
  obtain ⟨H,hH⟩ := CyclePilotNonsquare.chooseHalf (K := Q) hchar
  let e0 := equiv H hH
  have hs : 2 ≤ Fintype.card (Pos H) := by
    have hc := card_axis H hH
    omega
  let k := Fintype.card (Pos H)-2
  have hk : k+2=Fintype.card (Pos H) := Nat.sub_add_cancel hs
  let l : Pos H ≃ Fin (k+2) := (Fintype.equivFin (Pos H)).trans (finCongr hk.symm)
  let ec := Equiv.optionCongr (Equiv.prodCongr (Equiv.refl Bool) l)
  let e := e0.symm.trans ec
  have hz : e0.symm 0=none := by
    apply e0.injective
    rw [e0.apply_symm_apply]
    rfl
  have hflip (t : Option (Bool × Pos H)) :
      ec (flip t)=axisRef (ec t) := by
    rcases t with _|⟨b,i⟩
    · rfl
    · cases b <;> rfl
  obtain ⟨c,hcn,hcs⟩ := nonzeroSum k a ha0 ha1 (-1)
  obtain ⟨d,hdn,hds⟩ := nonzeroSum k a ha0 ha1 0
  refine ⟨k,e,c,d,?_,?_,hcs,hds,hcn,hdn⟩
  · change ec (e0.symm 0)=none
    rw [hz]
    rfl
  · intro x
    change ec (e0.symm (-x))=axisRef (ec (e0.symm x))
    rw [equiv_neg H hH x]
    exact hflip _

/-- A harmonic positive-half mask on two axes, with reflection defined
simultaneously. Both individual coordinate sums vanish. -/
theorem two_axis_mask (hqchar : ringChar Q≠2) (hrchar : ringChar R≠2)
    (hqc : 5≤Fintype.card Q) (hrc : 5≤Fintype.card R)
    (a : F) (ha0 : a≠0) (ha1 : a≠1) :
    ∃ A : Q×R → F, A (0,0)=1 ∧
      (∀ x : Q×R,x≠(0,0) → (A x≠0 ∧ A (-x)=0) ∨ (A x=0 ∧ A (-x)≠0)) ∧
      (∀ y : R,∑ x : Q,A (x,y)=0) ∧ (∀ x : Q,∑ y : R,A (x,y)=0) := by
  classical
  obtain ⟨k,e,c,d,he0,hen,hcs,hds,hcn,hdn⟩ := chooseAxis (Q := Q) hqchar hqc a ha0 ha1
  obtain ⟨l,e',c',d',he'0,he'n,hc's,hd's,hc'n,hd'n⟩ := chooseAxis (Q := R) hrchar hrc a ha0 ha1
  let A0 : Unit → F := fun _ => 1
  let B0 : Unit → F := fun _ => 0
  let o0 : Unit → Bool := fun _ => true
  let Ap : Q → F := fun x => plus A0 B0 c d () (e x)
  let Bp : Q → F := fun x => minus A0 B0 c d () (e x)
  let op : Q → Bool := fun x => orient o0 () (e x)
  have hsupport (x : Q) : (Ap x≠0 ↔ op x=true) ∧ (Bp x≠0 ↔ op x=false) :=
    support o0 A0 B0 c d (by simp [A0,o0]) (by simp [B0,o0]) hcn hdn () (e x)
  have hpSum : (∑ x,Ap x)=0 ∧ (∑ x,Bp x)=0 := by
    dsimp [Ap,Bp]
    rw [Equiv.sum_comp e,Equiv.sum_comp e]
    exact newAxis A0 B0 c d hcs hds ()
  have hpo : ∀ x : Q,x≠0 → op (-x) = !(op x) := by
    intro x hx
    dsimp [op]
    rw [hen]
    exact reflect_orientation o0 id () (by simp [o0]) () (e x)
      (fun h => hx (e.injective ((congrArg Prod.snd h).trans he0.symm)))
  let A : Q×R → F := fun p => plus Ap Bp c' d' p.1 (e' p.2)
  let o : Q×R → Bool := fun p => orient op p.1 (e' p.2)
  have hAo (p : Q×R) : A p≠0 ↔ o p=true :=
    (support op Ap Bp c' d' (fun x => (hsupport x).1) (fun x => (hsupport x).2)
      hc'n hd'n p.1 (e' p.2)).1
  have hoo (p : Q×R) (hp : p≠(0,0)) : o (-p) = !(o p) := by
    rcases p with ⟨x,y⟩
    change orient op (-x) (e' (-y)) = !(orient op x (e' y))
    rw [he'n]
    apply reflect_orientation op Neg.neg 0 hpo
    intro he
    apply hp
    have hx : x=0 := congrArg (fun z : Q × Axis (l+2) => z.1) he
    exact Prod.ext hx (e'.injective ((congrArg Prod.snd he).trans he'0.symm))
  refine ⟨A,?_,?_,?_,?_⟩
  · simp [A,Ap,A0,plus,he0,he'0]
  · intro x hx
    exact maskSplit o A Neg.neg (0,0) hoo hAo x hx
  · intro y
    exact (oldAxis Ap Bp c' d' id hpSum.1 hpSum.2 (e' y)).1
  · intro x
    change (∑ y,plus Ap Bp c' d' x (e' y))=0
    rw [Equiv.sum_comp e']
    exact (newAxis Ap Bp c' d' hc's hd's x).1

#print axioms chooseAxis
#print axioms two_axis_mask
end CyclePilotProductMask
