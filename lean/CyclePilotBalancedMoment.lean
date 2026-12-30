import CyclePilotFiniteScalarFilter
import CyclePilotBalancedRows

/-! Exact finite auxiliary-character factorization of D/S pair moments.
No approximations or algebraic norm estimates enter these expectations. -/
noncomputable section
namespace CyclePilotBalancedMoment
open Finset AddChar CyclePilotProductCharacters CyclePilotCharacterWindow
open scoped ComplexConjugate
variable {q n : ℕ} [Fact q.Prime]
abbrev U (q : ℕ) := {a:ZMod q // a≠0}
abbrev V (q n : ℕ) := Fin n→ZMod q

def atom {G H : Type*} (f : G→H→ZMod q) (C : G→V q n)
    (a : U q×V q n) (i : G) (b : H) : Circle :=
  cyclicChar q a.1.val (f i b) * piChar a.2 (C i)

theorem scalar_sum (x : ZMod q) :
    (∑ a : U q,ch (cyclicChar q a.val) x)=
    if x=0 then ((q:ℂ)-1) else -1 := by
  classical
  by_cases hx:x=0
  · rw [if_pos hx,hx]
    simp only [ch,map_zero_eq_one,Circle.coe_one,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [Fintype.card_subtype_compl]
    simp
    have hq : 1≤q := (Fact.out : q.Prime).one_lt.le
    rw [Nat.cast_sub hq]; norm_num
  · rw [if_neg hx]
    exact nonzero_sum (cyclicChar q) (cyclicChar_sym q) (cyclicChar_sep q) x hx

theorem vector_sum (x : V q n) :
    (∑ a : V q n,ch (piChar a) x)=if x=0 then (Fintype.card (V q n):ℂ) else 0 := by
  classical
  by_cases hx:x=0
  · simp [hx,ch]
  · rw [if_neg hx]
    exact full_sum piChar piChar_sym piChar_sep x hx

theorem pair_diff {G H : Type*} (f : G→H→ZMod q) (C : G→V q n)
    (a : U q×V q n) (i j : G) (b c : H) :
    (atom f C a i b:ℂ)*conj (atom f C a j c:ℂ) =
      ch (cyclicChar q a.1.val) (f i b-f j c)*ch (piChar a.2) (C i-C j) := by
  simp only [atom,ch, map_sub_eq_div,Circle.coe_mul,Circle.coe_div]
  rw [map_mul]
  simp only [← Circle.coe_inv_eq_conj,div_eq_mul_inv,Circle.coe_inv]
  ring

theorem pair_sum {G H : Type*} (f : G→H→ZMod q) (C : G→V q n)
    (a : U q×V q n) (i j : G) (b c : H) :
    (atom f C a i b:ℂ)*(atom f C a j c:ℂ) =
      ch (cyclicChar q a.1.val) (f i b+f j c)*ch (piChar a.2) (C i+C j) := by
  simp only [atom,ch,Circle.coe_mul,map_add_eq_mul]
  ring

theorem sum_diff {G H : Type*} (f : G→H→ZMod q) (C : G→V q n)
    (i j : G) (b c : H) :
    (∑ a : U q×V q n,(atom f C a i b:ℂ)*conj (atom f C a j c:ℂ)) =
      if C i=C j then (Fintype.card (V q n):ℂ)*
        (if f i b=f j c then ((q:ℂ)-1) else -1) else 0 := by
  classical
  simp_rw [pair_diff]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,vector_sum,← sum_mul,scalar_sum,sub_eq_zero]
  split_ifs <;> ring

theorem sum_sum {G H : Type*} (f : G→H→ZMod q) (C : G→V q n)
    (hC : ∀ i j,C i+C j≠0) (i j : G) (b c : H) :
    (∑ a : U q×V q n,(atom f C a i b:ℂ)*(atom f C a j c:ℂ))=0 := by
  classical
  simp_rw [pair_sum]
  rw [Fintype.sum_prod_type]
  simp [← mul_sum,vector_sum,hC]

#print axioms scalar_sum
#print axioms vector_sum
#print axioms pair_diff
#print axioms pair_sum
#print axioms sum_diff
#print axioms sum_sum
end CyclePilotBalancedMoment
