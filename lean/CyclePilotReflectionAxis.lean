import CyclePilotTriangular

/-! A reflection axis for an arbitrary finite field of odd characteristic.
The representation exposes one center and H positive/negative pairs.
It supplies the top-field shrinking label and the harmonic half-mask. -/
noncomputable section
namespace CyclePilotReflectionAxis
open Finset
open scoped Classical
variable {Q F : Type*} [Field Q] [Field F]

abbrev Pos (H : Q → Prop) := {x : Q // x ≠ 0 ∧ H x}

def point (H : Q → Prop) : Option (Bool × Pos H) → Q
  | none => 0
  | some (true,i) => i.val
  | some (false,i) => -i.val

def flip {H : Q → Prop} : Option (Bool × Pos H) → Option (Bool × Pos H)
  | none => none
  | some (b,i) => some (!b,i)

theorem point_flip (H : Q → Prop) (t : Option (Bool × Pos H)) :
    point H (flip t) = -point H t := by
  rcases t with _|⟨b,i⟩
  · simp [point,flip]
  · cases b <;> simp [point,flip]

/-- Any half choice respecting negation gives a bijective axis. -/
def equiv (H : Q → Prop) (hh : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x)) :
    Option (Bool × Pos H) ≃ Q := by
  classical
  let inv : Q → Option (Bool × Pos H) := fun x =>
    if h0 : x=0 then none
    else if h : H x then some (true,⟨x,h0,h⟩)
    else some (false,⟨-x,neg_ne_zero.mpr h0,(hh x h0).2 h⟩)
  refine {toFun := point H, invFun := inv, left_inv := ?_, right_inv := ?_}
  · unfold Function.LeftInverse
    intro t
    dsimp [inv]
    rcases t with _ | ⟨b,i⟩
    · simp [point]
    · cases b
      · have hn : ¬H (-i.val) := fun h => (hh i.val i.property.1).1 h i.property.2
        simp [point,i.property.1,hn]
      · simp [point,i.property.1,i.property.2]
  · intro x
    dsimp [inv]
    split_ifs <;> simp [point, *]

theorem equiv_flip (H : Q → Prop) (hh : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x))
    (t : Option (Bool × Pos H)) : equiv H hh (flip t) = -(equiv H hh t) :=
  point_flip H t

theorem equiv_neg (H : Q → Prop) (hh : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x)) (x : Q) :
    (equiv H hh).symm (-x) = flip ((equiv H hh).symm x) := by
  apply (equiv H hh).injective
  rw [equiv_flip]
  simp

def forget {H : Q → Prop} : Option (Bool × Pos H) → Option (Pos H)
  | none => none
  | some (_,i) => some i

theorem forget_eq {H : Q → Prop} (t u : Option (Bool × Pos H)) :
    forget t = forget u ↔ t=u ∨ t=flip u := by
  rcases t with _|⟨b,i⟩ <;> rcases u with _|⟨b',i'⟩
  · simp [forget,flip]
  · simp [forget,flip]
  · simp [forget,flip]
  · cases b <;> cases b' <;> simp [forget,flip]

theorem card_axis [Fintype Q] (H : Q → Prop)
    (hh : ∀ x, x ≠ 0 → (H (-x) ↔ ¬H x)) :
    Fintype.card Q = 2 * Fintype.card (Pos H) + 1 := by
  classical
  have h := Fintype.card_congr (equiv H hh)
  simpa using h.symm

/-- Top label on Q: retain only the unsigned half index, inject
these pairs into F, then shift by the exact field average. -/
theorem exists_top [Fintype Q] [Fintype F] (hqchar : ringChar Q ≠ 2)
    (hcard : (Fintype.card Q + 1)/2 ≤ Fintype.card F)
    (hunit : (Fintype.card Q : F) ≠ 0) :
    ∃ g : Q → F, (∑ x, g x) = 0 ∧
      ∀ x y, g x = g y ↔ x=y ∨ x= -y := by
  classical
  obtain ⟨H,hh⟩ := CyclePilotNonsquare.chooseHalf (K := Q) hqchar
  let e := equiv H hh
  have he : Fintype.card (Option (Pos H)) ≤ Fintype.card F := by
    rw [Fintype.card_option]
    have hc := card_axis H hh
    omega
  obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le he
  let g0 := fun x : Q => inj (forget (e.symm x))
  let avg := (∑ x, g0 x) / (Fintype.card Q : F)
  refine ⟨fun x => g0 x - avg, ?_, ?_⟩
  · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    dsimp [avg]
    field_simp
    simp
  · intro x y
    simp only [sub_left_inj,g0, inj.injective.eq_iff, forget_eq]
    rw [← equiv_neg H hh y]
    exact or_congr e.symm.injective.eq_iff e.symm.injective.eq_iff

/-- One harmonic mask on the upper axis, supported by a half choice
plus the center. The nonzero-sum lemma supplies all coefficients. -/
theorem exists_mask [Fintype Q] (hqchar : ringChar Q ≠ 2)
    (hqc : 5 ≤ Fintype.card Q) (a : F) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ A : Q → F, A 0 = 1 ∧ (∑ x, A x) = 0 ∧
      ∀ x, x ≠ 0 → (A x ≠ 0 ∧ A (-x) = 0) ∨ (A x = 0 ∧ A (-x) ≠ 0) := by
  classical
  obtain ⟨H,hh⟩ := CyclePilotNonsquare.chooseHalf (K := Q) hqchar
  let e := equiv H hh
  have hs : 2 ≤ Fintype.card (Pos H) := by
    have hc := card_axis H hh
    omega
  let k := Fintype.card (Pos H) - 2
  have hk : k+2 = Fintype.card (Pos H) := Nat.sub_add_cancel hs
  obtain ⟨c,hcn,hcs⟩ := CyclePilotHarmonicMask.nonzeroSum k a ha0 ha1 (-1)
  let l : Pos H ≃ Fin (k+2) := (Fintype.equivFin (Pos H)).trans (finCongr hk.symm)
  let A0 : Option (Bool × Pos H) → F := fun t => match t with
    | none => 1
    | some (true,i) => c (l i)
    | some (false,_) => 0
  let A := fun x : Q => A0 (e.symm x)
  have hz : e.symm 0 = none := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  refine ⟨A,by simp [A,A0,hz], ?_, ?_⟩
  · change (∑ x, A0 (e.symm x)) = 0
    rw [Equiv.sum_comp]
    simp only [Fintype.sum_option,Fintype.sum_prod_type,A0,Fintype.sum_bool,
      sum_const_zero,add_zero]
    rw [Equiv.sum_comp l c,hcs,add_neg_cancel]
  · intro x hx
    dsimp [A]
    rw [equiv_neg H hh x]
    generalize ht : e.symm x = t
    rcases t with _|⟨b,i⟩
    · exact False.elim (hx (e.symm.injective (ht.trans hz.symm)))
    · cases b <;> simp [A0,flip,hcn]
/-- Same-size top label, needed for residue lifts instead of strict shrinking. -/
theorem top_same [Fintype Q] (hcard : 5 ≤ Fintype.card Q) :
    (∑ x : Q, x^2) = 0 ∧ (∀ x y : Q, x^2 = y^2 ↔ x=y ∨ x= -y) := by
  exact ⟨FiniteField.sum_pow_lt_card_sub_one Q 2 (by omega),
    fun _ _ => sq_eq_sq_iff_eq_or_eq_neg⟩

#print axioms top_same
#print axioms equiv_flip
#print axioms equiv_neg
#print axioms forget_eq
#print axioms card_axis
#print axioms exists_top
#print axioms exists_mask
end CyclePilotReflectionAxis
