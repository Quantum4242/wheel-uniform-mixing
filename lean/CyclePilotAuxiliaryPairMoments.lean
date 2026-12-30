import CyclePilotAuxiliaryWordMoments

/-! Ordinary, anomalous, and selected power moments are instances of the
same finite auxiliary word theorem. -/
noncomputable section
namespace CyclePilotAuxiliaryPairMoments
open scoped BigOperators ComplexConjugate
open Finset CyclePilotWordPhaseAlgebra CyclePilotAuxiliaryWordMoments
variable {X K J : Type} [Fintype X] [DecidableEq X] [Fintype K] [Fintype J]

def single (x : X) (k : ℤ) (i : X) : ℤ := if i=x then k else 0
def minusPair (x y : X) : X→ℤ := single x 1-single y 1
def plusPair (x y : X) : X→ℤ := single x 1+single y 1

theorem word_single (z : X→Circle) (x : X) (k : ℤ) :
    wordPhase z (single x k)=z x^k := by
  unfold wordPhase
  rw [Finset.prod_eq_single x]
  · simp [single]
  · intro i _ hi
    simp [single,hi]
  · simp

theorem word_minus (z : X→Circle) (x y : X) :
    (wordPhase z (minusPair x y):ℂ)=(z x:ℂ)*conj (z y:ℂ) := by
  rw [minusPair,wordPhase_sub,word_single,word_single,zpow_one,zpow_one,div_eq_mul_inv,
    Circle.coe_mul,Circle.coe_inv_eq_conj]

theorem word_plus (z : X→Circle) (x y : X) :
    (wordPhase z (plusPair x y):ℂ)=(z x:ℂ)*(z y:ℂ) := by
  rw [plusPair,wordPhase_add,word_single,word_single,zpow_one,zpow_one,Circle.coe_mul]

theorem charge_single (c : X→K→ℂ) (x : X) (k : ℤ) (l : K) :
    charge c (single x k) l=(k:ℂ)*c x l := by
  unfold charge
  rw [Finset.sum_eq_single x]
  · simp [single]
  · intro i _ hi
    simp [single,hi]
  · simp

theorem charge_minus (c : X→K→ℂ) (x y : X) (l : K) :
    charge c (minusPair x y) l=c x l-c y l := by
  unfold charge minusPair
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]
  change charge c (single x 1) l-charge c (single y 1) l=_
  rw [charge_single,charge_single]
  simp

theorem charge_plus (c : X→K→ℂ) (x y : X) (l : K) :
    charge c (plusPair x y) l=c x l+c y l := by
  unfold charge plusPair
  simp only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
  change charge c (single x 1) l+charge c (single y 1) l=_
  rw [charge_single,charge_single]
  simp

def tests (P : Finset ℤ) (x0 : X) : ((X×X×Fin 2)⊕(↥P))→X→ℤ
  | Sum.inl (x,y,b) => if b=0 then minusPair x y else plusPair x y
  | Sum.inr k => single x0 k.val

/-- Transfer the complete collection of selected word moments into the
three physical phase moment families. This statement isolates the
pure finite-algebra manipulation from an application's phase legality. -/
theorem read_pairs {A : Type} [Fintype A] (Z : A→X→Circle) (Q : A→ℝ)
    (z : J→X→Circle) (q : J→ℝ) (c : X→K→ℂ)
    (P : Finset ℤ) (x0 : X)
    (h : ∀ i : ((X×X×Fin 2)⊕(↥P)),
      (∑ a,(Q a:ℂ)*(wordPhase (Z a) (tests P x0 i):ℂ)) =
        if ∀ k,charge c (tests P x0 i) k=0 then
          ∑ j,(q j:ℂ)*(wordPhase (z j) (tests P x0 i):ℂ) else 0) :
    (∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*conj (Z a y:ℂ))=
      if c x=c y then ∑ j,(q j:ℂ)*(z j x:ℂ)*conj (z j y:ℂ) else 0) ∧
    (∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*(Z a y:ℂ))=
      if c x+c y=0 then ∑ j,(q j:ℂ)*(z j x:ℂ)*(z j y:ℂ) else 0) ∧
    (∀ k∈P,(∑ a,(Q a:ℂ)*((Z a x0)^k:Circle))=
      if ∀ l,(k:ℂ)*c x0 l=0 then ∑ j,(q j:ℂ)*((z j x0)^k:Circle) else 0) := by
  classical
  constructor
  · intro x y
    have he := h (Sum.inl (x,y,(0:Fin 2)))
    simp only [tests,ite_true,word_minus,charge_minus] at he
    simpa only [sub_eq_zero,← funext_iff,mul_assoc] using he
  constructor
  · intro x y
    have he := h (Sum.inl (x,y,(1:Fin 2)))
    simp only [tests,show (1:Fin 2)≠0 by decide,ite_false,word_plus,charge_plus] at he
    have hg : (∀ k,c x k+c y k=0) ↔ c x+c y=0 := by
      constructor
      · intro hh; funext k; exact hh k
      · intro hh k; exact congrFun hh k
    simpa only [hg,mul_assoc] using he
  · intro k hk
    have he := h (Sum.inr ⟨k,hk⟩)
    simpa only [tests,word_single,charge_single] using he

#print axioms word_minus
#print axioms word_plus
#print axioms charge_minus
#print axioms charge_plus
#print axioms read_pairs
end CyclePilotAuxiliaryPairMoments
