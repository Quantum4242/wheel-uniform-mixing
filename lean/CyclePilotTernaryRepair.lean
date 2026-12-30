import CyclePilotTernaryPhysical
import CyclePilotTupleBridge

/-! Generic ternary lowest-coordinate repair. The upper label target
is an arbitrary additive commutative group, not necessarily a field. -/
noncomputable section
namespace CyclePilotTernaryRepair
open Finset CyclePilotTuple
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {Y X : Type*} [AddCommGroup Y]

def scale3 (a : ZMod 3) (y : Y) : Y := if a=0 then (-2:ℤ) • y else y

theorem scale3_sum (y : Y) : ∑ a : ZMod 3,scale3 a y=0 := by
  have he (a : ZMod 3) : scale3 a y = y + (if a=0 then (-3:ℤ) • y else 0) := by
    by_cases h : a=0
    · simp [scale3,h]
      abel
    · simp [scale3,h]
  simp_rw [he]
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card]
  simp
  abel

def scale3Hom (a : ZMod 3) : Y→+Y where
  toFun := scale3 a
  map_zero' := by by_cases h : a=0 <;> simp [scale3,h]
  map_add' x y := by by_cases h : a=0 <;> simp [scale3,h,smul_add]

def repair (s : X→ZMod 3) (G : X→Y) (a : ZMod 3) (x : X) :
    ZMod 3×Y := (a*s x,scale3 a (G x))

/-- Reflection decoder with a unique exceptional ternary orbit at
the center. Avoidance is exactly the needed upper-label condition. -/
theorem repair_injective (r : X→X) (z : X) (hrz : r z=z)
    (s : X→ZMod 3) (hs0 : ∀ x,s x=0 ↔ x=z) (hsn : ∀ x,s (r x)= -s x)
    (G : X→Y) (hG : ∀ x y,G x=G y ↔ x=y ∨ x=r y)
    (hcan : Function.Injective (fun y : Y => (-2:ℤ) • y))
    (havoid : ∀ x,G z ≠ (-2:ℤ) • G x)
    (a b : ZMod 3) (x y : X) :
    repair s G a x=repair s G b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x=r y) := by
  classical
  have hsg (x : X) : G (r x)=G x := (hG _ _).2 (Or.inr rfl)
  have h3 : ∀ a b : ZMod 3,a≠0 → b≠0 → a=b ∨ a= -b := by decide
  constructor
  · intro he
    have h1 : a*s x=b*s y := congrArg Prod.fst he
    have h2 : scale3 a (G x)=scale3 b (G y) := congrArg Prod.snd he
    by_cases ha : a=0 <;> by_cases hb : b=0
    · have hxy : G x=G y := hcan (by simpa [scale3,ha,hb] using h2)
      rcases (hG x y).1 hxy with h|h
      · exact Or.inl ⟨ha.trans hb.symm,h⟩
      · exact Or.inr ⟨by simp [ha,hb],h⟩
    · have hy : y=z := (hs0 y).1 ((mul_eq_zero.mp (by simpa [ha] using h1.symm)).resolve_left hb)
      exact False.elim (havoid x (by simpa [scale3,ha,hb,hy] using h2.symm))
    · have hx : x=z := (hs0 x).1 ((mul_eq_zero.mp (by simpa [hb] using h1)).resolve_left ha)
      exact False.elim (havoid y (by simpa [scale3,ha,hb,hx] using h2))
    · have he' : G x=G y := by simpa [scale3,ha,hb] using h2
      by_cases hy : y=z
      · have hx : x=z := by rcases (hG x y).1 he' with h|h <;> simpa [hy,hrz] using h
        rcases h3 a b ha hb with hab|hab
        · exact Or.inl ⟨hab,by rw [hx,hy]⟩
        · exact Or.inr ⟨hab,by rw [hx,hy,hrz]⟩
      · have hsy : s y≠0 := fun hh=>hy ((hs0 y).1 hh)
        rcases (hG x y).1 he' with hxy|hxy
        · exact Or.inl ⟨mul_right_cancel₀ hsy (by simpa [hxy] using h1),hxy⟩
        · have hh : (-a)*s y=b*s y := by simpa [hxy,hsn,neg_mul,mul_neg] using h1
          have hh' := mul_right_cancel₀ hsy hh
          exact Or.inr ⟨by simpa using congrArg Neg.neg hh',hxy⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · simp [repair,hsn,scale3,hsg,neg_eq_zero]

/-- From the exact orientation-support mask, construct a sign-like
harmonic function (not necessarily ±1) on any finite prime tuple. -/
theorem mask_sign (ps : List PrimeNat) (A : Tuple ps→ZMod 3)
    (hA : ∀ x,x ≠ zero ps → (A x≠0 ∧ A (neg ps x)=0) ∨ (A x=0 ∧ A (neg ps x)≠0))
    (hAh : Harmonic ps A) :
    ∃ s : Tuple ps→ZMod 3, (∀ x,s x=0 ↔ x=zero ps) ∧
      (∀ x,s (neg ps x)= -s x) ∧ Harmonic ps s := by
  let s := fun x=>A x-A (neg ps x)
  refine ⟨s,?_,?_,?_⟩
  · intro x
    by_cases h : x=zero ps
    · simp [s,h,CyclePilotTuple.neg_zero]
    · rcases hA x h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [s,h,ha,hb]
  · intro x
    simp [s,CyclePilotTuple.neg_neg ps x,neg_sub]
  · simpa [s,sub_eq_add_neg] using harmonic_linear ps A (fun x=>A (neg ps x)) hAh
      (harmonic_reflect ps A hAh) 1 (-1)

/-- Exact generic ternary lowest-axis G decoder on arbitrary upper
prime list. The only extra upper premises are avoidance and injectivity
of -2 multiplication. Both harmonic directions are proved. -/
theorem tuple_repair (ps : List PrimeNat) (hp : ∀p∈ps,5≤p.val)
    (G : Tuple ps→Y) (hGh : Harmonic ps G)
    (hG : ∀ x y,G x=G y ↔ x=y ∨ x=neg ps y)
    (hcan : Function.Injective (fun y : Y=>(-2:ℤ) • y))
    (havoid : ∀ x,G (zero ps) ≠ (-2:ℤ) • G x) :
    ∃ L : ZMod 3→Tuple ps→ZMod 3×Y,
      (∀ a b x y,L a x=L b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x=neg ps y)) ∧
      (∀ x,∑ a,L a x=0) ∧ (∀ a,Harmonic ps (L a)) := by
  obtain ⟨A,_,hAh,hA⟩ := mask ps hp (2:ZMod 3) (by decide) (by decide)
  obtain ⟨s,hs0,hsn,hsh⟩ := mask_sign ps A hA hAh
  refine ⟨repair s G,repair_injective (neg ps) (zero ps) (CyclePilotTuple.neg_zero ps)
    s hs0 hsn G hG hcan havoid,?_,?_⟩
  · intro x
    have hs : ∑ a : ZMod 3,a=0 := by simpa using FiniteField.sum_pow_lt_card_sub_one (ZMod 3) 1 (by decide)
    apply Prod.ext
    · change AddMonoidHom.fst (ZMod 3) Y (∑ a,repair s G a x)=0
      rw [map_sum]
      simp [repair,← sum_mul,hs]
    · change AddMonoidHom.snd (ZMod 3) Y (∑ a,repair s G a x)=0
      rw [map_sum]
      exact scale3_sum (G x)
  · intro a
    apply harmonic_pair
    · simpa using harmonic_linear ps s (fun _=>0) hsh (harmonic_zero ps) a 0
    · exact harmonic_map ps G hGh (scale3Hom a)

/-- The top-center avoidance condition is preserved under one
ordinary low-axis extension if its lower zero flag is exact and
the upper scaling is an injective additive map. -/
theorem avoid_step {K : Type*} [Field K]
    (z : X) (U : X→Y) (hU : ∀ x,U z≠(-2:ℤ) • U x)
    (lower : K→X→K) (hzero : ∀ a x,lower a x=0 ↔ a=0)
    (s : K→Y→+Y) (hs : ∀ a,Function.Injective (s a))
    (h2 : (2:K)≠0)
    (a : K) (x : X) :
    (lower 0 z,s 0 (U z)) ≠ (-2:ℤ) • (lower a x,s a (U x)) := by
  intro he
  have h1 := congrArg Prod.fst he
  have h1' : lower a x=0 := by
    change lower 0 z = (-2:ℤ) • lower a x at h1
    rw [(hzero 0 z).2 rfl,zsmul_eq_mul] at h1
    have h := (mul_eq_zero.mp h1.symm).resolve_left (by simpa using neg_ne_zero.mpr h2)
    exact h
  have ha : a=0 := (hzero a x).1 h1'
  subst a
  have hR := congrArg Prod.snd he
  change s 0 (U z)=(-2:ℤ) • s 0 (U x) at hR
  rw [← map_zsmul] at hR
  exact hU x (hs 0 hR)

#print axioms scale3_sum
#print axioms repair_injective
#print axioms mask_sign
#print axioms tuple_repair
#print axioms avoid_step
end CyclePilotTernaryRepair
