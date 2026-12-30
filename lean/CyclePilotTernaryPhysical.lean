import CyclePilotTernaryTop
import CyclePilotTwoPrimePhysical

/-! Complete C_(3q), prime q >= 7, using the odd composite-prone
top modulus q-2. -/
noncomputable section
namespace CyclePilotTernary
open Finset
variable {M : ℕ} [NeZero M]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def scale (a : ZMod 3) : ZMod M := if a=0 then -2 else 1

theorem scale_sum : ∑ a : ZMod 3, (scale a : ZMod M) = 0 := by
  rw [show (fun a : ZMod 3 => (scale a : ZMod M)) =
    (fun a : ZMod 3 => 1-(if a=0 then 3 else 0)) by
      funext a
      by_cases ha : a=0 <;> simp [scale,ha] <;> ring]
  simp [sum_sub_distrib,ZMod.card]

/-- The upper orientation sign: zero at center, ±1 elsewhere,
odd under reflection and harmonic. -/
theorem exists_sign {Q : Type*} [Field Q] [Fintype Q] (hchar : ringChar Q ≠ 2) :
    ∃ s : Q → ZMod 3, (∀ x,s x=0 ↔ x=0) ∧
      (∀ x,s (-x) = -s x) ∧ (∑ x,s x)=0 := by
  classical
  obtain ⟨H,hH⟩ := CyclePilotNonsquare.chooseHalf (K := Q) hchar
  let s : Q → ZMod 3 := fun x => if x=0 then 0 else if H x then 1 else -1
  have hzero (x : Q) : s x=0 ↔ x=0 := by
    by_cases hx : x=0 <;> by_cases h : H x <;> simp [s,hx,h]
  have hodd (x : Q) : s (-x) = -s x := by
    by_cases hx : x=0
    · simp [s,hx]
    · by_cases h : H x
      · have hn : ¬H (-x) := fun hn => (hH x hx).1 hn h
        simp [s,hx,h,hn]
      · have hn : H (-x) := (hH x hx).2 h
        simp [s,hx,h,hn]
  refine ⟨s,hzero,hodd,?_⟩
  have he : (∑ x,s (-x)) = ∑ x,s x := Equiv.sum_comp (Equiv.neg Q) s
  simp only [hodd,sum_neg_distrib] at he
  have he' : (2:ZMod 3)*(∑ x,s x)=0 := by
    rw [two_mul]
    nth_rw 1 [← he]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp he').resolve_left (by decide)

/-- Exact reflection-injective, harmonic two-axis label.
Inputs g and s are furnished by the preceding constructions. -/
theorem label_from_top {Q : Type*} [Field Q] [Fintype Q]
    (h : ℕ) (hh : 3 ≤ h) (hM : M=2*h-1)
    (g : Q → ZMod M) (hg0 : g 0= -2) (hg1 : ∀ x,g x ≠ 1)
    (hgs : ∑ x,g x=0) (hg : ∀ x y,g x=g y ↔ x=y ∨ x= -y)
    (s : Q → ZMod 3) (hs0 : ∀ x,s x=0 ↔ x=0)
    (hsn : ∀ x,s (-x)= -s x) (hss : ∑ x,s x=0) :
    ∃ L : ZMod 3 → Q → ZMod 3 × ZMod M,
      (∀ a b x y,L a x=L b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x= -y)) ∧
      (∀ x,∑ a,L a x=0) ∧ (∀ a,∑ x,L a x=0) := by
  classical
  let L := fun a x => (a*s x,(scale a : ZMod M)*g x)
  have hsg (x : Q) : g (-x)=g x := (hg _ _).2 (Or.inr rfl)
  have hcan := cancel_neg_two h hh hM
  have h3 : ∀ a b : ZMod 3, a≠0 → b≠0 → a=b ∨ a= -b := by decide
  refine ⟨L,?_,?_,?_⟩
  · intro a b x y
    constructor
    · intro he
      have h1 : a*s x=b*s y := congrArg Prod.fst he
      have h2 : (scale a : ZMod M)*g x=scale b*g y := congrArg Prod.snd he
      by_cases ha : a=0 <;> by_cases hb : b=0
      · have hxy : g x=g y := hcan (by simpa [scale,ha,hb] using h2)
        rcases (hg x y).1 hxy with h|h
        · exact Or.inl ⟨ha.trans hb.symm,h⟩
        · exact Or.inr ⟨by simp [ha,hb],h⟩
      · have hy : y=0 := (hs0 y).1 ((mul_eq_zero.mp (by simpa [ha] using h1.symm)).resolve_left hb)
        have hxy : (-2:ZMod M)*g x=(-2)*1 := by simpa [scale,ha,hb,hy,hg0] using h2
        exact False.elim (hg1 x (hcan hxy))
      · have hx : x=0 := (hs0 x).1 ((mul_eq_zero.mp (by simpa [hb] using h1)).resolve_left ha)
        have hyx : (-2:ZMod M)*g y=(-2)*1 := by simpa [scale,ha,hb,hx,hg0] using h2.symm
        exact False.elim (hg1 y (hcan hyx))
      · have he' : g x=g y := by simpa [scale,ha,hb] using h2
        by_cases hy : y=0
        · have hx : x=0 := by rcases (hg x y).1 he' with h|h <;> simpa [hy] using h
          rcases h3 a b ha hb with hab|hab
          · exact Or.inl ⟨hab,by rw [hx,hy]⟩
          · exact Or.inr ⟨hab,by simp [hx,hy]⟩
        · have hsy : s y ≠ 0 := fun hh' => hy ((hs0 y).1 hh')
          rcases (hg x y).1 he' with hxy|hxy
          · exact Or.inl ⟨mul_right_cancel₀ hsy (by simpa [hxy] using h1),hxy⟩
          · have hh' : (-a)*s y=b*s y := by simpa [hxy,hsn,neg_mul,mul_neg] using h1
            have hh'' := mul_right_cancel₀ hsy hh'
            exact Or.inr ⟨by simpa using congrArg Neg.neg hh'',hxy⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · simp [L,hsn,scale,hsg,neg_eq_zero]
  · intro x
    have hsum : ∑ a : ZMod 3,a = 0 := by
      simpa using FiniteField.sum_pow_lt_card_sub_one (ZMod 3) 1 (by decide)
    apply Prod.ext
    · change AddMonoidHom.fst (ZMod 3) (ZMod M) (∑ a,L a x)=0
      rw [map_sum]
      simp [L,← sum_mul,hsum]
    · change AddMonoidHom.snd (ZMod 3) (ZMod M) (∑ a,L a x)=0
      rw [map_sum]
      simp [L,← sum_mul,scale_sum]
  · intro a
    apply Prod.ext
    · change AddMonoidHom.fst (ZMod 3) (ZMod M) (∑ x,L a x)=0
      rw [map_sum]
      simp [L,← mul_sum,hss]
    · change AddMonoidHom.snd (ZMod 3) (ZMod M) (∑ x,L a x)=0
      rw [map_sum]
      simp [L,← mul_sum,hgs]

/-- Numerical prime order q fixes the odd composite modulus q−2.
No prime-gap premise and no unproved label-existence premise. -/
theorem prime_ternary_label (q : ℕ) [Fact q.Prime] [NeZero (q-2)] (hq7 : 7 ≤ q) :
    ∃ L : ZMod 3 → ZMod q → ZMod 3 × ZMod (q-2),
      (∀ a b x y,L a x=L b y ↔ (a=b ∧ x=y) ∨ (a= -b ∧ x= -y)) ∧
      (∀ x,∑ a,L a x=0) ∧ (∀ a,∑ x,L a x=0) := by
  have hq : q.Prime := Fact.out
  obtain ⟨h,hqh⟩ := hq.odd_of_ne_two (by omega)
  have hh : 3≤h := by omega
  have hM : q-2=2*h-1 := by omega
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ringChar.eq (ZMod q) q]; omega
  obtain ⟨g,hg0,hg1,hgs,hg⟩ := special_top (M := q-2) (Q := ZMod q) h hh hM hchar
    (by simpa [ZMod.card] using hqh)
  obtain ⟨s,hs0,hsn,hss⟩ := exists_sign (Q := ZMod q) hchar
  exact label_from_top h hh hM g hg0 hg1 hgs hg s hs0 hsn hss

theorem finiteUniform_ternary (q : ℕ) [Fact q.Prime] (hq7 : 7 ≤ q) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0<t) ∧
      (∀ t ∈ T, 0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod (3*q),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/(3*q:ℕ) := by
  have hq : q.Prime := Fact.out
  letI : NeZero (q-2) := ⟨by omega⟩
  letI : NeZero (3*q) := ⟨by omega⟩
  obtain ⟨L,hL,hf,hg⟩ := prime_ternary_label q hq7
  have hm1 : 1 < Fintype.card (ZMod 3 × ZMod (q-2)) := by
    rw [Fintype.card_prod,ZMod.card,ZMod.card]; omega
  have hmn : Fintype.card (ZMod 3 × ZMod (q-2)) < 3*q := by
    rw [Fintype.card_prod,ZMod.card,ZMod.card]; omega
  exact CyclePilotAxis.finiteUniform_two_prime_tensor (p := 3) (q := q)
    (by decide) hq (by omega) (by decide) (hq.odd_of_ne_two (by omega)) (by omega)
    L (fun a b => (hL (-a) a (-b) b).2 (Or.inr ⟨rfl,rfl⟩))
    hf hg (fun a b x y => (hL a b x y).1) hm1 hmn

#print axioms scale_sum
#print axioms exists_sign
#print axioms label_from_top
#print axioms prime_ternary_label
#print axioms finiteUniform_ternary
end CyclePilotTernary
