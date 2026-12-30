import CyclePilotCoreMarginBlend
import CyclePilotCoreFinitePhysical

/-! Hide the finite support type of a margin law. High-level prime
induction now quantifies over a single proposition rather than an
ever-growing nested sum/product carrier. -/
noncomputable section
namespace CyclePilotCoreFiniteRetarget
open scoped BigOperators ComplexConjugate
open Finset
variable {m : ℕ} [NeZero m] [NeZero (2*m)]
variable {I J : Type} [Fintype I] [Fintype J]
variable {δ : ℝ} {powers : Finset ℤ}

def FiniteMarginLaw.reindex (A : FiniteMarginLaw m I δ powers) (e : J≃I) :
    FiniteMarginLaw m J δ powers where
  weight:=A.weight∘e
  phase:=A.phase∘e
  nonneg:=fun j=>A.nonneg (e j)
  mass:= (Equiv.sum_comp e A.weight).trans A.mass
  legal:=fun j=>A.legal (e j)
  reflect:=fun j i=>A.reflect (e j) i
  difference:=by
    intro h hh
    exact (Equiv.sum_comp e (fun a=>(A.weight a:ℂ)*
      ∑ j,(A.phase a (j+h):ℂ)*conj (A.phase a j:ℂ))).trans (A.difference h hh)
  anomalous:=by
    intro h
    exact (Equiv.sum_comp e (fun a=>(A.weight a:ℂ)*
      ∑ j,(A.phase a (j+h):ℂ)*(A.phase a j:ℂ))).trans (A.anomalous h)
  distinguished:=by
    intro k hk
    exact (Equiv.sum_comp e (fun a=>(A.weight a:ℂ)*
      ((A.phase a ((m/3:ℕ):ZMod m)^k:Circle):ℂ))).trans (A.distinguished k hk)

def HasMargin (m : ℕ) [NeZero m] (δ : ℝ) (powers : Finset ℤ) : Prop :=
  ∃ n : ℕ,Nonempty (FiniteMarginLaw m (Fin n) δ powers)

theorem HasMargin.ofLaw (A : FiniteMarginLaw m I δ powers) : HasMargin m δ powers :=
  ⟨Fintype.card I,⟨A.reindex (Fintype.equivFin I).symm⟩⟩

theorem HasMargin.thin (h : HasMargin m δ powers) (P : Finset ℤ) (hP : P⊆powers) :
    HasMargin m δ P := by
  obtain ⟨n,⟨A⟩⟩ := h
  exact ⟨n,⟨⟨A.weight,A.phase,A.nonneg,A.mass,A.legal,A.reflect,A.difference,A.anomalous,
    fun k hk=>A.distinguished k (hP hk)⟩⟩⟩

theorem HasMargin.retarget (h : HasMargin m δ powers) (ho : Odd m)
    (hp : ∀ k∈powers,k≠0) (ε : ℝ) (hε : 0≤ε) (hεδ : ε≤δ) :
    HasMargin m ε powers := by
  obtain ⟨n,⟨A⟩⟩ := h
  obtain ⟨k,⟨B⟩⟩ := CyclePilotCoreFiniteRetarget.retarget ho A hp ε hε hεδ
  exact HasMargin.ofLaw B

theorem HasMargin.congr {n : ℕ} [NeZero n] (h : m=n) (hm : HasMargin m δ powers) :
    HasMargin n δ powers := by subst n; exact hm

theorem HasMargin.physical (h : HasMargin m δ powers) (hm3 : 3≤m) (ho : Odd m) (hδ : 0<δ) :
    CyclePilotRadical.residueLaw (2*m) := by
  obtain ⟨n,⟨A⟩⟩ := h
  exact A.physical hm3 ho hδ

#print axioms HasMargin.physical
#print axioms FiniteMarginLaw.reindex
#print axioms HasMargin.ofLaw
#print axioms HasMargin.thin
#print axioms HasMargin.retarget
#print axioms HasMargin.congr
end CyclePilotCoreFiniteRetarget
