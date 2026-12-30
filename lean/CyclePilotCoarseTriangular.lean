import CyclePilotMarkedLower

/-! A reusable four-case triangular decoder with a single
reflection-commuting upper involution. It isolates the only new
combinatorial change needed in arbitrary lower-list recursion. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotDuplicateTop
open CyclePilotTriangular
variable {K X Y : Type*} [Field K] [AddCommGroup Y]

theorem coarse_triangular_step
    (P : K→K) (A : X→K) (r σ : X→X) (z : X)
    (hr : Function.Involutive r) (hrz : r z=z)
    (hσ : Function.Involutive σ) (hσz : σ z=z)
    (hcomm : ∀x,r (σ x)=σ (r x))
    (hAσ : ∀x,A (σ x)=A x) (hAz : A z=1)
    (hA : ∀x,x≠z → (A x≠0 ∧ A (r x)=0) ∨ (A x=0 ∧ A (r x)≠0))
    (hP : Function.Injective P) (hP0 : P 0=0)
    (hp0 : ∀a,P a+P (-a)=0 ↔ a=0)
    (hp : ∀a b,P a+P (-a)=P b+P (-b) ↔ a=b ∨ a= -b)
    (G : X→Y) (s : K→Y→+Y)
    (hG : ∀ x y,G x=G y ↔ x=y ∨ x=r y ∨ x=σ y ∨ x=r (σ y))
    (hs : ∀a,Function.Injective (s a)) (hflag : ∀a b,(a=0 ↔ b=0)→s a=s b)
    (a b : K) (x y : X) :
    (lower P A r a x,s a (G x))=(lower P A r b y,s b (G y)) ↔
      (a=b ∧ x=y) ∨ (a= -b ∧ x=r y) ∨
      (a=b ∧ x=σ y) ∨ (a= -b ∧ x=r (σ y)) := by
  have hneg (b : K) : s (-b)=s b := hflag _ _ (by simp)
  have hGr (x : X) : G (r x)=G x := (hG _ _).mpr (Or.inr (Or.inl rfl))
  have hGσ (x : X) : G (σ x)=G x := (hG _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hLσ (a : K) (x : X) : lower P A r a (σ x)=lower P A r a x := by
    simp [lower,hcomm,hAσ]
  constructor
  · intro he
    have hl : lower P A r a x=lower P A r b y := congrArg Prod.fst he
    have hu : s a (G x)=s b (G y) := congrArg Prod.snd he
    have hf : a=0 ↔ b=0 := by
      rw [← zero_flag P A r z hrz hAz hA hP hP0 hp0 a x,
        ← zero_flag P A r z hrz hAz hA hP hP0 hp0 b y,hl]
    have heG : G x=G y := hs a (by rw [← hflag a b hf] at hu; exact hu)
    rcases (hG x y).mp heG with hx|hx|hx|hx
    · subst x
      rcases lower_same P A r z hrz hAz hA hP hp a b y hl with hab|⟨hy,hab⟩
      · exact Or.inl ⟨hab,rfl⟩
      · exact Or.inr (Or.inl ⟨hab,by rw [hy,hrz]⟩)
    · subst x
      have hl' : lower P A r a (r y)=lower P A r (-b) (r y) := by rwa [lower_reflect P A r hr]
      rcases lower_same P A r z hrz hAz hA hP hp a (-b) (r y) hl' with hab|⟨hy,hab⟩
      · exact Or.inr (Or.inl ⟨hab,rfl⟩)
      · have hyz : y=z := by rw [← hr y,hy,hrz]
        exact Or.inl ⟨by simpa using hab,by rw [hy,hyz]⟩
    · subst x
      rw [hLσ] at hl
      rcases lower_same P A r z hrz hAz hA hP hp a b y hl with hab|⟨hy,hab⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hab,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hab,by rw [hy,hσz,hrz]⟩))
    · subst x
      have hl' : lower P A r a (r (σ y))=lower P A r (-b) (r (σ y)) := by
        rw [lower_reflect P A r hr,hLσ]
        exact hl
      rcases lower_same P A r z hrz hAz hA hP hp a (-b) (r (σ y)) hl' with hab|⟨hy,hab⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hab,rfl⟩))
      · have hsy : σ y=z := by rw [← hr (σ y),hy,hrz]
        exact Or.inr (Or.inr (Or.inl ⟨by simpa using hab,by rw [hy,hsy]⟩))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · rw [lower_reflect P A r hr,hneg,hGr]
    · rw [hLσ,hGσ]
    · rw [lower_reflect P A r hr,hLσ,hneg,hGr,hGσ]

theorem coarse_marker_separates
    (r σ : X→X) (G : X→Y) (W : X→ZMod 3)
    (hG : ∀ x y,G x=G y ↔ x=y ∨ x=r y ∨ x=σ y ∨ x=r (σ y))
    (hWr : ∀x,W (r x)=W x) (hWσ : ∀x,σ x≠x → W (σ x)≠W x)
    (x y : X) : (G x,W x)=(G y,W y) ↔ x=y ∨ x=r y := by
  constructor
  · intro he
    rcases (hG x y).mp (congrArg Prod.fst he) with h|h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have hw := congrArg Prod.snd he
      rw [h] at hw
      by_cases hs : σ y=y
      · exact Or.inl (h.trans hs)
      · exact False.elim (hWσ y hs hw)
    · have hw := congrArg Prod.snd he
      rw [h,hWr] at hw
      by_cases hs : σ y=y
      · exact Or.inr (h.trans (congrArg r hs))
      · exact False.elim (hWσ y hs hw)
  · rintro (rfl|h)
    · rfl
    · exact Prod.ext ((hG _ _).mpr (Or.inr (Or.inl h))) (by rw [h,hWr])

#print axioms coarse_triangular_step
#print axioms coarse_marker_separates
end CyclePilotDuplicateTop
