import CyclePilotSixteenMixedTop
import CyclePilotFullAntisymTuple

/-! Sign-class invariants independent of the concrete prime axes.
An injective zero-flag scale on the first tuple and equal sign classes
on the marker suffice for both collision and center-avoidance tests. -/
noncomputable section
namespace CyclePilotSixteenMixed
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem class_mul_cancel {u v x y : ZMod 7} (hu : u≠0)
    (hv : sameClass u v) (he : sameClass (u*x) (v*y)) : sameClass x y := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases hv with hv|hv <;> rcases he with he|he
  · left; rw [← hv] at he; exact mul_left_cancel₀ hu he
  · right; rw [← hv,← mul_neg] at he; exact mul_left_cancel₀ hu he
  · right; rw [show v=-u by rw [hv,neg_neg],neg_mul,← mul_neg] at he; exact mul_left_cancel₀ hu he
  · left; rw [show v=-u by rw [hv,neg_neg],neg_mul,neg_neg] at he; exact mul_left_cancel₀ hu he

theorem W_class {h : ℕ} (a b : ZMod (2*h+1)) (he : a=0 ↔ b=0) :
    sameClass (CyclePilotSixteenCentral.W a) (CyclePilotSixteenCentral.W b) := by
  by_cases ha : a=0
  · rw [ha,he.mp ha]; exact Or.inl rfl
  have hb : b≠0 := fun hb=>ha (he.mpr hb)
  rcases CyclePilotSixteenCentral.W_nonzero_digit a ha with h|h <;>
    rcases CyclePilotSixteenCentral.W_nonzero_digit b hb with h'|h' <;>
    rw [h,h'] <;> decide

/-- Six invariant requirements. The two marker signs are deliberately
identified, except in regular-row signed comparisons, which decode H. -/
structure ClassLabels (X Y : Type*) [AddCommGroup Y] (r : X→X) (z : X) where
  G : X→Y
  H : X→Y
  c : X→ZMod 7
  d : X→ZMod 7
  Gref : ∀ x,G (r x)=G x
  Href : ∀ x,H (r x)= -H x
  cref : ∀ x,c (r x)=c x
  dref : ∀ x,d (r x)=d x
  Hinj : Function.Injective H
  cn : ∀ x,c x≠0
  dn : ∀ x,d x≠0
  Geq : ∀ x y,G x=G y → sameClass (c x) (c y) → x=y ∨ x=r y
  Gopp : ∀ x y,G x= -G y → ¬sameClass (c x) (c y)
  GH : ∀ x y,G x=H y ∨ G x= -H y → ¬sameClass (c x) (d y)
  GGcenter : ∀ x,G z=(2:ℤ) • G x ∨ G z=(-2:ℤ) • G x →
      ¬sameClass (c z) (2*c x)
  GHcenter : ∀ x,G z=(2:ℤ) • H x ∨ G z=(-2:ℤ) • H x →
      ¬sameClass (c z) (2*d x)

variable {K X Y : Type*} [Field K] [AddCommGroup Y] {r : X→X} {z : X}

/-- A projection collision by a nonzero integer multiplier reveals the
low zero flags and extracts the same upper multiplier. -/
theorem projection_decode (P Q : K→X→K) (U V : X→Y)
    (hP : ∀ a x,P a x=0 ↔ a=0) (hQ : ∀ a x,Q a x=0 ↔ a=0)
    (s : K→Y→+Y) (hs : ∀ a,Function.Injective (s a))
    (hf : ∀ a b,(a=0 ↔ b=0) → s a=s b)
    (a b : K) (x y : X) (j : ℤ) (hj : (j:K)≠0)
    (he : (P a x,s a (U x))= j • (Q b y,s b (V y))) :
    (a=0 ↔ b=0) ∧ U x=j • V y := by
  have h₁ : P a x=j • Q b y := congrArg Prod.fst he
  have h₂ : s a (U x)=j • s b (V y) := congrArg Prod.snd he
  have hflag : a=0 ↔ b=0 := by
    rw [← hP a x,← hQ b y,h₁,zsmul_eq_mul,mul_eq_zero]
    simp [hj]
  rw [← hf a b hflag,← map_zsmul] at h₂
  exact ⟨hflag,hs a h₂⟩

/-- Once flags agree, marker sign classes cancel. This holds for any
integer multiplier in the upper group, including the ternary ±2. -/
theorem marked_decode (W : K→ZMod 7) (hW : ∀ a,W a≠0)
    (hWf : ∀ a b,(a=0 ↔ b=0) → sameClass (W a) (W b))
    (a b : K) (hflag : a=0 ↔ b=0)
    (x y : ZMod 7) (k : ZMod 7) (he : sameClass (W a*x) (k*(W b*y))) :
    sameClass x (k*y) := by
  apply class_mul_cancel (hW a) (hWf a b hflag)
  simpa [mul_comm,mul_left_comm,mul_assoc] using he

/-- Abstract ordinary low-axis extension. No harmonic assumption is
needed in this purely algebraic decoder; harmonicity is checked separately. -/
def extend (B : ClassLabels X Y r z) (hr : Function.Involutive r) (hrz : r z=z)
    (P Q : K→X→K)
    (hP : ∀ a x,P a x=0 ↔ a=0) (hQ : ∀ a x,Q a x=0 ↔ a=0)
    (hPr : ∀ a x,P (-a) (r x)=P a x)
    (hQr : ∀ a x,Q (-a) (r x)= -Q a x)
    (hPsep : ∀ a b x,P a x=P b x → a=b ∨ (x=z ∧ a= -b))
    (hQsep : ∀ a b x,Q a x=Q b x → a=b)
    (s : K→Y→+Y) (hs : ∀ a,Function.Injective (s a))
    (hf : ∀ a b,(a=0 ↔ b=0) → s a=s b)
    (W : K→ZMod 7) (hW : ∀ a,W a≠0)
    (hWf : ∀ a b,(a=0 ↔ b=0) → sameClass (W a) (W b))
    (hWr : ∀ a,W (-a)=W a) (h2 : (2:K)≠0) :
    ClassLabels (K×X) (K×Y) (fun x=>(-x.1,r x.2)) (0,z) := by
  let G' : K×X→K×Y := fun x=>(P x.1 x.2,s x.1 (B.G x.2))
  let H' : K×X→K×Y := fun x=>(Q x.1 x.2,s x.1 (B.H x.2))
  let c' : K×X→ZMod 7 := fun x=>W x.1*B.c x.2
  let d' : K×X→ZMod 7 := fun x=>W x.1*B.d x.2
  have sn (a : K) : s (-a)=s a := hf _ _ (by simp)
  have decG (x y : K×X) (k : ℤ) (hk : (k:K)≠0)
      (he : G' x=k • G' y) (hc : sameClass (c' x) ((k:ZMod 7)*c' y)) :
      B.G x.2=k • B.G y.2 ∧ sameClass (B.c x.2) ((k:ZMod 7)*B.c y.2) := by
    obtain ⟨hflag,hu⟩ := projection_decode P P B.G B.G hP hP s hs hf _ _ _ _ k hk he
    exact ⟨hu,marked_decode W hW hWf _ _ hflag _ _ _ hc⟩
  have decGH (x y : K×X) (k : ℤ) (hk : (k:K)≠0)
      (he : G' x=k • H' y) (hc : sameClass (c' x) ((k:ZMod 7)*d' y)) :
      B.G x.2=k • B.H y.2 ∧ sameClass (B.c x.2) ((k:ZMod 7)*B.d y.2) := by
    obtain ⟨hflag,hu⟩ := projection_decode P Q B.G B.H hP hQ s hs hf _ _ _ _ k hk he
    exact ⟨hu,marked_decode W hW hWf _ _ hflag _ _ _ hc⟩
  have class_neg (a b : ZMod 7) (hh : sameClass a b) : sameClass a (-b) := by
    rcases hh with h|h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  refine {
    G := G', H := H', c := c', d := d',
    Gref := ?_, Href := ?_, cref := ?_, dref := ?_, Hinj := ?_,
    cn := fun x=>mul_ne_zero (hW _) (B.cn _), dn := fun x=>mul_ne_zero (hW _) (B.dn _),
    Geq := ?_, Gopp := ?_, GH := ?_, GGcenter := ?_, GHcenter := ?_
  }
  · intro x
    apply Prod.ext
    · exact hPr _ _
    · change s (-x.1) (B.G (r x.2))=s x.1 (B.G x.2)
      rw [sn,B.Gref]
  · intro x
    apply Prod.ext
    · exact hQr _ _
    · change s (-x.1) (B.H (r x.2))= -(s x.1 (B.H x.2))
      rw [sn,B.Href,map_neg]
  · intro x
    change W (-x.1)*B.c (r x.2)=W x.1*B.c x.2
    rw [hWr,B.cref]
  · intro x
    change W (-x.1)*B.d (r x.2)=W x.1*B.d x.2
    rw [hWr,B.dref]
  · intro x y he
    obtain ⟨_,hu⟩ := projection_decode Q Q B.H B.H hQ hQ s hs hf x.1 y.1 x.2 y.2 1 (by simp) (by simpa [H'] using he)
    have hy := B.Hinj (by simpa using hu)
    have hl : Q x.1 x.2=Q y.1 y.2 := congrArg Prod.fst he
    rw [hy] at hl
    exact Prod.ext (hQsep _ _ _ hl) hy
  · intro x y he hc
    obtain ⟨hu,hd⟩ := decG x y 1 (by simp) (by simpa using he) (by simpa using hc)
    have hl : P x.1 x.2=P y.1 y.2 := congrArg Prod.fst he
    rcases B.Geq _ _ (by simpa using hu) (by simpa using hd) with hy|hy
    · rw [hy] at hl
      rcases hPsep _ _ _ hl with ha|⟨hz,ha⟩
      · exact Or.inl (Prod.ext ha hy)
      · exact Or.inr (Prod.ext ha (by rw [hy,hz,hrz]))
    · rw [hy,← hPr y.1 y.2] at hl
      rcases hPsep _ _ _ hl with ha|⟨hz,ha⟩
      · exact Or.inr (Prod.ext ha hy)
      · have hzy : y.2=z := by rw [← hr y.2, hz,hrz]
        exact Or.inl (Prod.ext (by simpa using ha) (by rw [hy,hzy,hrz]))
  · intro x y he hc
    obtain ⟨hu,hd⟩ := decG x y (-1) (by simp) (by simpa using he) (by simpa using class_neg _ _ hc)
    exact B.Gopp _ _ (by simpa using hu) (by simpa using class_neg _ _ hd)
  · intro x y he hc
    rcases he with he|he
    · obtain ⟨hu,hd⟩ := decGH x y 1 (by simp) (by simpa using he) (by simpa using hc)
      exact B.GH _ _ (Or.inl (by simpa using hu)) (by simpa using hd)
    · obtain ⟨hu,hd⟩ := decGH x y (-1) (by simp) (by simpa using he) (by simpa using class_neg _ _ hc)
      exact B.GH _ _ (Or.inr (by simpa using hu)) (by simpa using class_neg _ _ hd)
  · intro x he hc
    rcases he with he|he
    · obtain ⟨hu,hd⟩ := decG (0,z) x 2 (by simpa using h2) he (by simpa using hc)
      exact B.GGcenter _ (Or.inl hu) (by simpa using hd)
    · obtain ⟨hu,hd⟩ := decG (0,z) x (-2) (by simpa using neg_ne_zero.mpr h2) he (by simpa [neg_mul] using class_neg _ _ hc)
      exact B.GGcenter _ (Or.inr hu) (by simpa [neg_mul] using class_neg _ _ hd)
  · intro x he hc
    rcases he with he|he
    · obtain ⟨hu,hd⟩ := decGH (0,z) x 2 (by simpa using h2) he (by simpa using hc)
      exact B.GHcenter _ (Or.inl hu) (by simpa using hd)
    · obtain ⟨hu,hd⟩ := decGH (0,z) x (-2) (by simpa using neg_ne_zero.mpr h2) he (by simpa [neg_mul] using class_neg _ _ hc)
      exact B.GHcenter _ (Or.inr hu) (by simpa [neg_mul] using class_neg _ _ hd)

#print axioms class_mul_cancel
#print axioms projection_decode
#print axioms marked_decode
#print axioms extend
end CyclePilotSixteenMixed
