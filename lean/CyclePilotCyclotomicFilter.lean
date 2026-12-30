import CyclePilotPrimeIntroCRT
import Mathlib.NumberTheory.Cyclotomic.Basic

/-! The auxiliary finite-field spectral labels have exactly the desired
reflection equivalences and no opposite pair. This eliminates all
cyclotomic norm estimates: the only equation is a quadratic factorization. -/
noncomputable section
namespace CyclePilotCyclotomicFilter
open Finset CyclePilotPrimeIntroCRT
variable {m : ℕ} [NeZero m] {K : Type*} [Field K] {ζ : K}

def root (h : IsPrimitiveRoot ζ m) (i : ZMod m) : K :=
  (((IsPrimitiveRoot.isUnit_unit (NeZero.ne m) h).zmodEquivZPowers i).toMul.val : K)

theorem root_injective (h : IsPrimitiveRoot ζ m) : Function.Injective (root h) := by
  intro i j he
  apply (IsPrimitiveRoot.isUnit_unit (NeZero.ne m) h).zmodEquivZPowers.injective
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Units.ext he

theorem root_zero (h : IsPrimitiveRoot ζ m) : root h 0 = 1 := by
  simp [root]

theorem root_add (h : IsPrimitiveRoot ζ m) (i j : ZMod m) :
    root h (i+j) = root h i*root h j := by
  simp [root,map_add]

theorem root_nat (h : IsPrimitiveRoot ζ m) (i : ℕ) : root h (i:ZMod m)=ζ^i := by
  simp [root]

theorem root_mul_neg (h : IsPrimitiveRoot ζ m) (i : ZMod m) :
    root h i*root h (-i)=1 := by rw [← root_add,add_neg_cancel,root_zero]

theorem root_nonzero (h : IsPrimitiveRoot ζ m) (i : ZMod m) : root h i≠0 := by
  intro h0
  have hx := root_mul_neg h i
  rw [h0,zero_mul] at hx
  exact zero_ne_one hx

theorem root_fibre (h : IsPrimitiveRoot ζ m) : Harmonic (root h) := by
  intro p hp hpm x
  have hd := Nat.div_mul_cancel hpm
  have hpos : 0<m/p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) hpm) hp.pos
  have hz : IsPrimitiveRoot (ζ^(m/p)) p := by
    exact IsPrimitiveRoot.pow (a:=m/p) (b:=p) (by rw [hd];exact NeZero.pos m) (by rw [hd];exact h) rfl
  have hn (l : ℕ) : root h x*(ζ^(m/p))^l = root h (x+l • ((m/p:ℕ):ZMod m)) := by
    rw [root_add]
    congr 1
    rw [nsmul_eq_mul,← Nat.cast_mul,root_nat,mul_comm l (m/p),pow_mul]
  simp_rw [← hn]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun l:ℕ=>(ζ^(m/p))^l) p,hz.geom_sum_eq_zero hp.one_lt,mul_zero]

def label (h : IsPrimitiveRoot ζ m) (i : ZMod m) : K := root h i + root h (-i)

theorem label_harmonic (h : IsPrimitiveRoot ζ m) : Harmonic (label h) := by
  intro p hp hpm x
  simp only [label,sum_add_distrib,root_fibre h p hp hpm x,zero_add]
  have he (l : Fin p) : root h (-(x+(l:ℕ) • ((m/p:ℕ):ZMod m))) =
      root h (-x)* (root h (-((m/p:ℕ):ZMod m)))^(l:ℕ) := by
    rw [neg_add,root_add,← neg_nsmul]
    congr 1
    induction (l:ℕ) with
    | zero => simp [root_zero]
    | succ n ih => rw [succ_nsmul,root_add,ih,pow_succ]
  simp_rw [he,← mul_sum]
  have hd := Nat.div_mul_cancel hpm
  have hz : IsPrimitiveRoot (ζ^(m/p)) p := by
    exact IsPrimitiveRoot.pow (a:=m/p) (b:=p) (by rw [hd];exact NeZero.pos m) (by rw [hd];exact h) rfl
  have hn : root h (-((m/p:ℕ):ZMod m))=(ζ^(m/p))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← root_nat h (m/p),mul_comm,root_mul_neg]
  rw [hn,Fin.sum_univ_eq_sum_range (fun l:ℕ=>(ζ^(m/p))⁻¹^l) p,hz.inv.geom_sum_eq_zero hp.one_lt,mul_zero]

theorem label_eq_iff (h : IsPrimitiveRoot ζ m) (i j : ZMod m) :
    label h i=label h j ↔ i=j ∨ i= -j := by
  constructor
  · intro he
    have hi := root_mul_neg h i
    have hj := root_mul_neg h j
    have hp : (root h i-root h j)*(root h i-root h (-j))=0 := by
      unfold label at he
      linear_combination root h i*he-hi+hj
    rcases mul_eq_zero.mp hp with hp|hp
    · left; exact root_injective h (sub_eq_zero.mp hp)
    · right; exact root_injective h (sub_eq_zero.mp hp)
  · rintro (rfl|rfl)
    · rfl
    · simp [label,add_comm]

theorem label_opposite (h : IsPrimitiveRoot ζ m) (hm : Odd m) (h2 : (2:K)≠0)
    (i j : ZMod m) : label h i+label h j≠0 := by
  intro he
  have hi := root_mul_neg h i
  have hj := root_mul_neg h j
  have hp : (root h i+root h j)*(root h i+root h (-j))=0 := by
    unfold label at he
    linear_combination root h i*he-hi+hj
  have hpow (x : ZMod m) : root h x^m=1 := by
    rw [show root h x=ζ^x.val by rw [← root_nat h x.val,ZMod.natCast_zmod_val]]
    rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  have opp (x y : ZMod m) (hh : root h x+root h y=0) : False := by
    have heq := eq_neg_of_add_eq_zero_left hh
    have hpn := congrArg (fun a:K=>a^m) heq
    rw [hpow,hm.neg_pow,hpow] at hpn
    apply h2
    linear_combination hpn
  rcases mul_eq_zero.mp hp with hh|hh
  · exact opp i j hh
  · exact opp i (-j) hh

#print axioms root_injective
#print axioms root_zero
#print axioms root_add
#print axioms root_nat
#print axioms root_fibre
#print axioms label_harmonic
#print axioms label_eq_iff
#print axioms label_opposite
end CyclePilotCyclotomicFilter
