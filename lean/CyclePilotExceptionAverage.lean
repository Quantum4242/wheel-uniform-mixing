import CyclePilotExceptionTwirl

/-! Exact normalized overlap averages: one scalar twirl replaces the
entire family of regular subsets by two displacement formulas. -/
noncomputable section
namespace CyclePilotExceptionAverage
open scoped BigOperators ComplexConjugate
open Finset CyclePilotExceptionOverlap CyclePilotExceptionRowTransfer CyclePilotExceptionTwirl
open CyclePilotPrimeIntroCRT CyclePilotExceptionLayout CyclePilotExceptionGrid
open CyclePilotExceptionPhysicalPairs CyclePilotCoreFiniteRetarget CyclePilotCoreRowLaw
open CyclePilotCorrelation CyclePilotPhaseCriterion
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (2*m)] [NeZero (m*p)]
variable [Fact p.Prime] {A J : Type} [Fintype A] [Fintype J]

def rowValue (r : ℕ) (δ : ℝ) (hc : m.Coprime p) (h : ZMod (m*p)) : ℝ :=
  if (crt hc h).2=0 then 1-δ*r
  else (r:ℝ)*(r-1)/((p:ℝ)-1)*(if (crt hc h).1=0 then (m:ℝ) else -δ)+1-(r:ℝ)/((p:ℝ)-1)

theorem average_overlap_cast (R : Finset (ZMod p)) (h : ZMod p) (hh : h≠0) :
    ∑ u : Nonzero (p:=p),(overlap R (u.val*h):ℂ)=(R.card:ℂ)*(R.card-1) := by
  have he := congrArg (fun n:ℕ=>(n:ℂ)) (twirl_overlap R h hh)
  push_cast at he
  linear_combination he

theorem average_midpoint_cast (hp : Odd p) (R : Finset (ZMod p))
    (hR : (0:ZMod p)∉R) (h : ZMod p) (hh : h≠0) :
    ∑ u : Nonzero (p:=p),(if midpoint p hp (u.val*h)∈R then (0:ℂ) else 1)=
      (Fintype.card (Nonzero (p:=p)):ℂ)-R.card := by
  have he := congrArg (fun n:ℕ=>(n:ℂ)) (twirl_exception R (midpoint p hp h) (midpoint_ne_zero p hp h hh) hR)
  push_cast at he
  simp_rw [midpoint_mul]
  rw [card_nonzero]
  have hpos : 1≤p := (Fact.out : Nat.Prime p).pos
  rw [Nat.cast_sub hpos] 
  simp only [Nat.cast_one] at *
  have he' : (∑ u : Nonzero (p:=p),if u.val*midpoint p hp h∈R then (0:ℂ) else 1)+R.card=(p:ℂ)-1 := by
    simpa [Nat.cast_sub hpos] using he
  linear_combination he'

theorem twirl_actual_diff {δ : ℝ} {P : Finset ℤ} (L : FiniteMarginLaw m J δ P)
    (hm : Odd m) (hp : Odd p) (hc : m.Coprime p)
    (R : Finset (ZMod p)) (hR : ∀ c,-c∈R ↔ c∈R) (h0 : (0:ZMod p)∉R)
    (Z : A→ZMod (m*p)→Circle) (Q : A→ℝ)
    (hD : ∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*conj (Z a y:ℂ))=
      CyclePilotExceptionRowFormula.differenceTarget R (CyclePilotExceptionFilteredMoments.baseD L.phase L.weight) (crt hc x) (crt hc y))
    (h : ZMod (m*p)) (hh : h≠0) :
    (∑ a : A×Nonzero (p:=p),(twirlWeight Q a:ℂ)*
      ∑ x,(twirlPhase hc Z a (x+h):ℂ)*conj (twirlPhase hc Z a x:ℂ))=
      (rowValue R.card δ hc h:ℂ) := by
  classical
  rw [twirl_moment hc Z Q (fun a b=>(a:ℂ)*conj (b:ℂ))]
  have hrow (u : Nonzero (p:=p)) := fixed_actual_diff L hm hp hc R hR Z Q hD
    ((liftUnit hc u:ZMod (m*p))*h) (fun hz=>hh ((liftUnit hc u).isUnit.mul_left_cancel (by simpa using hz)))
  simp only [lift_coordinates] at hrow
  simp_rw [hrow]
  have hp1 : 1<p := (Fact.out : Nat.Prime p).one_lt
  have hcard : (Fintype.card (Nonzero (p:=p)):ℂ)=(p:ℂ)-1 := by
    rw [card_nonzero,Nat.cast_sub hp1.le,Nat.cast_one]
  have hC : (Fintype.card (Nonzero (p:=p)):ℂ)≠0 := by
    rw [hcard]; exact sub_ne_zero.mpr (by exact_mod_cast hp1.ne')
  by_cases hv : (crt hc h).2=0
  · have hu : (crt hc h).1≠0 := by
      intro he; apply hh; apply (crt hc).injective; rw [map_zero]; exact Prod.ext he hv
    simp only [hv,mul_zero,overlap_zero,if_neg hu,midpoint_zero,h0,if_false,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hC]
    simp [rowValue,hv]
    ring
  · rw [sum_add_distrib,← sum_mul,average_overlap_cast R _ hv,average_midpoint_cast hp R h0 _ hv,hcard]
    simp [rowValue,hv]
    have hn : (p:ℂ)-1≠0 := by rw [← hcard];exact hC
    split_ifs <;> push_cast <;> field_simp [hn] <;> ring

theorem twirl_actual_sum {δ : ℝ} {P : Finset ℤ} (L : FiniteMarginLaw m J δ P)
    (hc : m.Coprime p) (R : Finset (ZMod p)) (Z : A→ZMod (m*p)→Circle) (Q : A→ℝ)
    (hS : ∀ x y,(∑ a,(Q a:ℂ)*(Z a x:ℂ)*(Z a y:ℂ))=
      CyclePilotExceptionRowFormula.sumTarget R (CyclePilotExceptionFilteredMoments.baseS L.phase L.weight) (crt hc x) (crt hc y))
    (h : ZMod (m*p)) :
    ∑ a : A×Nonzero (p:=p),(twirlWeight Q a:ℂ)*
      ∑ x,(twirlPhase hc Z a (x+h):ℂ)*(twirlPhase hc Z a x:ℂ)=0 := by
  rw [twirl_moment hc Z Q (fun a b=>(a:ℂ)*(b:ℂ))]
  simp_rw [fixed_actual_sum L hc R Z Q hS]
  simp

#print axioms average_midpoint_cast
#print axioms twirl_actual_diff
#print axioms twirl_actual_sum
end CyclePilotExceptionAverage
