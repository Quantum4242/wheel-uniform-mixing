import CyclePilotTernaryRepair

/-! Marked ternary repair: a nonzero even marker resolves the extra
center-versus-normal collisions and any previous marked reflection
ambiguity. The old unmarked avoidance hypothesis is not necessary. -/
open scoped BigOperators
noncomputable section
namespace CyclePilotTernaryRepair
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {X Y : Type*} [AddCommGroup Y]

def markedRepair (s : X→ZMod 3) (G : X→Y) (W : X→ZMod 3)
    (a : ZMod 3) (x : X) : (ZMod 3×Y)×ZMod 3 := (repair s G a x,W x)

theorem marked_repair_injective (r : X→X) (z : X) (hrz : r z=z)
    (s : X→ZMod 3) (hs0 : ∀ x,s x=0 ↔ x=z) (hsn : ∀ x,s (r x)= -s x)
    (G : X→Y) (W : X→ZMod 3)
    (hG : ∀ x y,(G x,W x)=(G y,W y) ↔ x=y ∨ x=r y)
    (hcan : Function.Injective (fun y : Y => (-2:ℤ) • y))
    (havoid : ∀ x,G z=(-2:ℤ) • G x → W z≠W x)
    (a b : ZMod 3) (x y : X) :
    markedRepair s G W a x=markedRepair s G W b y ↔
      (a=b ∧ x=y) ∨ (a= -b ∧ x=r y) := by
  classical
  have hsg (x : X) : G (r x)=G x := congrArg Prod.fst ((hG _ _).2 (Or.inr rfl))
  have hsw (x : X) : W (r x)=W x := congrArg Prod.snd ((hG _ _).2 (Or.inr rfl))
  have h3 : ∀ a b : ZMod 3,a≠0 → b≠0 → a=b ∨ a= -b := by decide
  constructor
  · intro he
    have hre : repair s G a x=repair s G b y := congrArg Prod.fst he
    have h1 : a*s x=b*s y := congrArg Prod.fst hre
    have h2 : scale3 a (G x)=scale3 b (G y) := congrArg Prod.snd hre
    have hw : W x=W y := congrArg Prod.snd he
    by_cases ha : a=0 <;> by_cases hb : b=0
    · have hxy : G x=G y := hcan (by simpa [scale3,ha,hb] using h2)
      rcases (hG x y).1 (Prod.ext hxy hw) with h|h
      · exact Or.inl ⟨ha.trans hb.symm,h⟩
      · exact Or.inr ⟨by simp [ha,hb],h⟩
    · have hy : y=z := (hs0 y).1 ((mul_eq_zero.mp (by simpa [ha] using h1.symm)).resolve_left hb)
      exact False.elim (havoid x (by simpa [scale3,ha,hb,hy] using h2.symm) (by simpa [hy] using hw.symm))
    · have hx : x=z := (hs0 x).1 ((mul_eq_zero.mp (by simpa [hb] using h1)).resolve_left ha)
      exact False.elim (havoid y (by simpa [scale3,ha,hb,hx] using h2) (by simpa [hx] using hw))
    · have he' : G x=G y := by simpa [scale3,ha,hb] using h2
      by_cases hy : y=z
      · have hx : x=z := by rcases (hG x y).1 (Prod.ext he' hw) with h|h <;> simpa [hy,hrz] using h
        rcases h3 a b ha hb with hab|hab
        · exact Or.inl ⟨hab,by rw [hx,hy]⟩
        · exact Or.inr ⟨hab,by rw [hx,hy,hrz]⟩
      · have hsy : s y≠0 := fun hh=>hy ((hs0 y).1 hh)
        rcases (hG x y).1 (Prod.ext he' hw) with hxy|hxy
        · exact Or.inl ⟨mul_right_cancel₀ hsy (by simpa [hxy] using h1),hxy⟩
        · have hh : (-a)*s y=b*s y := by simpa [hxy,hsn,neg_mul,mul_neg] using h1
          have hh' := mul_right_cancel₀ hsy hh
          exact Or.inr ⟨by simpa using congrArg Neg.neg hh',hxy⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · simp [markedRepair,repair,hsn,scale3,hsg,hsw,neg_eq_zero]

theorem marked_repair_no_opposite (z : X)
    (s : X→ZMod 3) (hs0 : ∀ x,s x=0 ↔ x=z)
    (G : X→Y) (W : X→ZMod 3)
    (hopp : ∀ x y,G x≠ -G y)
    (hcan : Function.Injective (fun y : Y => (-2:ℤ) • y))
    (havoid : ∀ x,G z=(2:ℤ) • G x → W z≠ -W x)
    (a b : ZMod 3) (x y : X) :
    markedRepair s G W a x≠ -markedRepair s G W b y := by
  intro he
  have hre : repair s G a x= -repair s G b y := congrArg Prod.fst he
  have h1 : a*s x= -(b*s y) := congrArg Prod.fst hre
  have h2 : scale3 a (G x)= -scale3 b (G y) := congrArg Prod.snd hre
  have hw : W x= -W y := congrArg Prod.snd he
  by_cases ha : a=0 <;> by_cases hb : b=0
  · apply hopp x y
    apply hcan
    simpa [scale3,ha,hb,smul_neg] using h2
  · have hmul : b*s y=0 := by rw [ha,zero_mul] at h1; exact neg_eq_zero.mp h1.symm
    have hy : y=z := (hs0 y).1 ((mul_eq_zero.mp hmul).resolve_left hb)
    have hu : (-2:ℤ) • G x= -G z := by simpa [scale3,ha,hb,hy] using h2
    apply havoid x ?_ (by simpa [hy] using congrArg Neg.neg hw.symm)
    calc
      G z= -((-2:ℤ) • G x) := by rw [hu,neg_neg]
      _ = (2:ℤ) • G x := by rw [← neg_smul]; norm_num
  · have hx : x=z := (hs0 x).1 ((mul_eq_zero.mp (by simpa [hb] using h1)).resolve_left ha)
    have hu : G z= -((-2:ℤ) • G y) := by simpa [scale3,ha,hb,hx] using h2
    exact havoid y (by rw [hu,← neg_smul]; norm_num) (by simpa [hx] using hw)
  · exact hopp x y (by simpa [scale3,ha,hb] using h2)

#print axioms marked_repair_injective
#print axioms marked_repair_no_opposite
end CyclePilotTernaryRepair
