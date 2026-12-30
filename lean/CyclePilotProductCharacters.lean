import CyclePilotCorrelatedAbstractCharacters
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
namespace CyclePilotProductCharacters
open Finset AddChar CyclePilotCharacterWindow
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- For a symmetric separating character family, the coefficient sum is zero
at each nonzero group label. -/
theorem full_sum (χ : G→AddChar G Circle)
    (hsym : ∀ a x,χ a x=χ x a)
    (hsep : ∀ x:G,x≠0 → ∃ a,χ a x≠1) (x : G) (hx : x≠0) :
    ∑ a : G,ch (χ a) x = 0 := by
  let f : AddChar G ℂ := Circle.coeHom.compAddChar (χ x)
  have hf : f≠1 := by
    obtain ⟨a,ha⟩ := hsep x hx
    intro h
    apply ha
    rw [hsym]
    apply Subtype.coe_injective
    have hh := congrArg (fun q : AddChar G ℂ=>q a) h
    change ((χ x a : Circle):ℂ) = (1:ℂ) at hh
    exact hh
  have h := AddChar.sum_eq_zero_of_ne_one hf
  change (∑ a : G,ch (χ x) a)=0 at h
  calc
    _ = ∑ a : G,ch (χ x) a := sum_congr rfl (fun a _=>congrArg Subtype.val (hsym a x))
    _ = 0 := h

/-- Exclude the zero coefficient. This is exactly the table used by the
correlated finite-character law. -/
theorem nonzero_sum [DecidableEq G] (χ : G→AddChar G Circle)
    (hsym : ∀ a x,χ a x=χ x a) (hsep : ∀ x:G,x≠0 → ∃ a,χ a x≠1)
    (x : G) (hx : x≠0) :
    ∑ a : {a:G // a≠0},ch (χ a.1) x = -1 := by
  classical
  have hu : (univ : Finset {a:G // a≠0}) = (univ:Finset G).subtype (fun a=>a≠0) := by ext a; simp
  rw [hu]
  rw [Finset.sum_subtype_eq_sum_filter (fun a : G=>ch (χ a) x)]
  have h := Finset.sum_erase_add (s := (univ:Finset G)) (f := fun a=>ch (χ a) x) (mem_univ 0)
  rw [full_sum χ hsym hsep x hx] at h
  rw [show ch (χ 0) x=1 by simp [ch,hsym 0 x]] at h
  rw [show ((univ:Finset G).filter (fun a=>a≠0))=univ.erase 0 by ext a; simp]
  linear_combination h

variable {ι : Type*} [Fintype ι] {N : ι→ℕ} [∀ i,NeZero (N i)]

def piChar (a : ∀ i,ZMod (N i)) : AddChar (∀ i,ZMod (N i)) Circle where
  toFun x := ∏ i,ZMod.toCircle (a i*x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply,mul_add,map_add_eq_mul]
    rw [prod_mul_distrib]

theorem piChar_sym (a x : ∀ i,ZMod (N i)) : piChar a x=piChar x a := by
  change (∏ i,ZMod.toCircle (a i*x i))=(∏ i,ZMod.toCircle (x i*a i))
  simp_rw [mul_comm (a _) (x _)]

theorem piChar_sep (x : ∀ i,ZMod (N i)) (hx : x≠0) :
    ∃ a,piChar a x≠1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
    by_contra! h
    exact hx (funext h)
  let a : ∀ j,ZMod (N j) := Function.update 0 i 1
  refine ⟨a,?_⟩
  change (∏ j,ZMod.toCircle (a j*x j))≠1
  rw [Finset.prod_eq_single i]
  · simp only [a,Function.update_self,one_mul]
    intro h
    apply hi
    apply ZMod.injective_toCircle
    simpa using h
  · intro j _ hj
    simp [a,Function.update_of_ne hj]
  · simp

variable {H : Type*} [AddCommGroup H] [Fintype H]

def prodChar (χ : G→AddChar G Circle) (ψ : H→AddChar H Circle)
    (a : G×H) : AddChar (G×H) Circle where
  toFun x := χ a.1 x.1 * ψ a.2 x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add_eq_mul]
    ac_rfl

theorem prodChar_sym (χ : G→AddChar G Circle) (ψ : H→AddChar H Circle)
    (hχ : ∀ a x,χ a x=χ x a) (hψ : ∀ a x,ψ a x=ψ x a) (a x : G×H) :
    prodChar χ ψ a x=prodChar χ ψ x a := by
  change χ a.1 x.1 * ψ a.2 x.2 = χ x.1 a.1 * ψ x.2 a.2
  rw [hχ a.1 x.1,hψ a.2 x.2]

theorem prodChar_sep (χ : G→AddChar G Circle) (ψ : H→AddChar H Circle)
    (hχ : ∀ a x,χ a x=χ x a) (hψ : ∀ a x,ψ a x=ψ x a)
    (sχ : ∀ x:G,x≠0 → ∃ a,χ a x≠1) (sψ : ∀ x:H,x≠0 → ∃ a,ψ a x≠1)
    (x : G×H) (hx : x≠0) : ∃ a,prodChar χ ψ a x≠1 := by
  by_cases h : x.1=0
  · obtain ⟨b,hb⟩ := sψ x.2 (fun h'=>hx (Prod.ext h h'))
    refine ⟨(0,b),?_⟩
    change χ 0 x.1 * ψ b x.2 ≠ 1
    simpa [hχ 0 x.1] using hb
  · obtain ⟨a,ha⟩ := sχ x.1 h
    refine ⟨(a,0),?_⟩
    change χ a x.1 * ψ 0 x.2 ≠ 1
    simpa [hψ 0 x.2] using ha

def cyclicChar (K : ℕ) [NeZero K] (a : ZMod K) : AddChar (ZMod K) Circle where
  toFun x := ZMod.toCircle (a*x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add,map_add_eq_mul]

theorem cyclicChar_sym (K : ℕ) [NeZero K] (a x : ZMod K) :
    cyclicChar K a x=cyclicChar K x a := by change ZMod.toCircle (a*x)=ZMod.toCircle (x*a); rw [mul_comm]

theorem cyclicChar_sep (K : ℕ) [NeZero K] (x : ZMod K) (hx : x≠0) :
    ∃ a,cyclicChar K a x≠1 := by
  refine ⟨1,?_⟩
  intro h
  apply hx
  apply ZMod.injective_toCircle
  simpa [cyclicChar] using h

#print axioms nonzero_sum
#print axioms piChar_sep
#print axioms prodChar_sep
#print axioms cyclicChar_sep
end CyclePilotProductCharacters
