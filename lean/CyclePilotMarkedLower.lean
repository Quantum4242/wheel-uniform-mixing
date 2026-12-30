import CyclePilotTriangular

/-! Marked lower-axis decoder. If the upper main projection has a
collision, its two reflection pairs have exactly equal mask amplitudes
and distinct even markers. No need to put the marker into the scaler. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotDuplicateTop
open CyclePilotTriangular
variable {K X Y : Type*} [Field K] [AddCommGroup Y]

def Flat (A : X→K) (r : X→X) (x : X) : Prop :=
  (A x=1 ∧ A (r x)=0) ∨ (A x=0 ∧ A (r x)=1)

def markedLower (P : K→K) (A : X→K) (r : X→X)
    (G : X→Y) (s : K→Y→+Y) (W : X→ZMod 3) (v : K→ZMod 3)
    (a : K) (x : X) : (K×Y)×ZMod 3 :=
  ((lower P A r a x,s a (G x)),v a*W x)

theorem marked_lower_injective
    (P : K→K) (A : X→K) (r : X→X) (z : X)
    (hr : Function.Involutive r) (hrz : r z=z)
    (hAz : A z=1)
    (hA : ∀ x,x≠z → (A x≠0 ∧ A (r x)=0) ∨ (A x=0 ∧ A (r x)≠0))
    (hP : Function.Injective P) (hP0 : P 0=0)
    (hp0 : ∀ a,P a+P (-a)=0 ↔ a=0)
    (hp : ∀ a b,P a+P (-a)=P b+P (-b) ↔ a=b ∨ a= -b)
    (G : X→Y) (s : K→Y→+Y) (W : X→ZMod 3) (v : K→ZMod 3)
    (hG : ∀ x y,G x=G y → x=y ∨ x=r y ∨
      (W x≠W y ∧ Flat A r x ∧ Flat A r y))
    (hGr : ∀ x,G (r x)=G x) (hWr : ∀ x,W (r x)=W x)
    (hs : ∀ a,Function.Injective (s a))
    (hflag : ∀ a b,(a=0 ↔ b=0) → s a=s b)
    (hv : ∀ a,v a≠0) (hvr : ∀ a,v (-a)=v a)
    (a b : K) (x y : X) :
    markedLower P A r G s W v a x=markedLower P A r G s W v b y ↔
      (a=b ∧ x=y) ∨ (a= -b ∧ x=r y) := by
  have hneg (b : K) : s (-b)=s b := hflag _ _ (by simp)
  constructor
  · intro he
    have he0 := congrArg Prod.fst he
    have hL : lower P A r a x=lower P A r b y := congrArg Prod.fst he0
    have hR : s a (G x)=s b (G y) := congrArg Prod.snd he0
    have hw : v a*W x=v b*W y := congrArg Prod.snd he
    have hf : a=0 ↔ b=0 := by
      rw [← zero_flag P A r z hrz hAz hA hP hP0 hp0 a x,
        ← zero_flag P A r z hrz hAz hA hP hP0 hp0 b y,hL]
    have hu : G x=G y := hs a (by rw [← hflag a b hf] at hR; exact hR)
    rcases hG x y hu with h|h|⟨hwne,hx,hy⟩
    · subst x
      rcases lower_same P A r z hrz hAz hA hP hp a b y hL with hab|⟨hy,hab⟩
      · exact Or.inl ⟨hab,rfl⟩
      · exact Or.inr ⟨hab,by rw [hy,hrz]⟩
    · subst x
      have hL' : lower P A r a (r y)=lower P A r (-b) (r y) := by
        rw [lower_reflect P A r hr b y]
        exact hL
      rcases lower_same P A r z hrz hAz hA hP hp a (-b) (r y) hL' with hab|⟨hy,hab⟩
      · exact Or.inr ⟨hab,rfl⟩
      · have hyz : y=z := by
          calc
            y=r (r y) := (hr y).symm
            _=z := by rw [hy,hrz]
        exact Or.inl ⟨by simpa using hab,by rw [hy,hyz]⟩
    · have hab : a=b ∨ a= -b := by
        unfold Flat at hx hy
        rcases hx with hx|hx <;> rcases hy with hy|hy
        · left; exact hP (by simpa [lower,hx.1,hx.2,hy.1,hy.2] using hL)
        · right; exact hP (by simpa [lower,hx.1,hx.2,hy.1,hy.2] using hL)
        · right
          have h := hP (by simpa [lower,hx.1,hx.2,hy.1,hy.2] using hL)
          exact neg_eq_iff_eq_neg.mp h
        · left
          exact neg_injective (hP (by simpa [lower,hx.1,hx.2,hy.1,hy.2] using hL))
      have hvab : v a=v b := by rcases hab with h|h <;> rw [h] <;> simp [hvr]
      rw [hvab] at hw
      exact False.elim (hwne (mul_left_cancel₀ (hv b) hw))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · simp [markedLower,lower_reflect P A r hr,hneg,hGr,hWr,hvr]

theorem marked_lower_noopp
    (P : K→K) (A : X→K) (r : X→X) (z : X)
    (hrz : r z=z) (hAz : A z=1)
    (hA : ∀ x,x≠z → (A x≠0 ∧ A (r x)=0) ∨ (A x=0 ∧ A (r x)≠0))
    (hP : Function.Injective P) (hP0 : P 0=0)
    (hp0 : ∀ a,P a+P (-a)=0 ↔ a=0)
    (G : X→Y) (s : K→Y→+Y) (W : X→ZMod 3) (v : K→ZMod 3)
    (hGn : ∀ x y,G x≠ -G y)
    (hs : ∀ a,Function.Injective (s a))
    (hflag : ∀ a b,(a=0 ↔ b=0) → s a=s b)
    (a b : K) (x y : X) :
    markedLower P A r G s W v a x≠ -markedLower P A r G s W v b y := by
  intro he
  have he0 := congrArg Prod.fst he
  have hL : lower P A r a x= -lower P A r b y := congrArg Prod.fst he0
  have hR : s a (G x)= -s b (G y) := congrArg Prod.snd he0
  have hf : a=0 ↔ b=0 := by
    rw [← zero_flag P A r z hrz hAz hA hP hP0 hp0 a x,
      ← zero_flag P A r z hrz hAz hA hP hP0 hp0 b y,hL,neg_eq_zero]
  rw [← hflag a b hf,← map_neg] at hR
  exact hGn x y (hs a hR)

#print axioms marked_lower_injective
#print axioms marked_lower_noopp
end CyclePilotDuplicateTop
