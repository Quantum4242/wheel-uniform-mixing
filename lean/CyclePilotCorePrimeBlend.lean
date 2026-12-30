import CyclePilotCoreExceptionMixture
import CyclePilotExceptionPositiveLaw

/-! Physical row-law composition for prime introduction: choose the
mixture of two exception sizes, then mix with the balanced negative law.
All input laws have actual legal phases and selected nonzero powers. -/
noncomputable section
namespace CyclePilotCorePrimeBlend
open scoped BigOperators ComplexConjugate
open Finset CyclePilotPrimeIntroCRT CyclePilotCoreFiniteRetarget CyclePilotCoreRowLaw
open CyclePilotExceptionAverage CyclePilotCoreExceptionMixture
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)] [Fact p.Prime]
variable {J K V : Type} [Fintype J] [Fintype K] [Fintype V]

def changeRows {N : ℕ} [NeZero N] {A : Type} [Fintype A] {D E : ZMod N→ℝ}
    {P : Finset ℤ} (L : RowLaw N A D P) (h : ∀ x≠0,D x=E x) : RowLaw N A E P where
  weight := L.weight
  phase := L.phase
  nonneg := L.nonneg
  mass := L.mass
  legal := L.legal
  reflect := L.reflect
  difference := by intro x hx; rw [L.difference x hx,h x hx]
  anomalous := L.anomalous
  distinguished := L.distinguished

theorem combine_rows (hc : m.Coprime p) (ρ : ℝ) (rA rB : ℕ) (θ r : ℝ)
    (hp : 1<(p:ℝ)) (hρ : 0<ρ) (hθ : 0≤θ) (hθ1 : θ≤1)
    (hr : θ*rA+(1-θ)*rB=r)
    (ha : θ*rA*(rA-1)+(1-θ)*rB*(rB-1)=r*(p-ρ-1))
    {P : Finset ℤ}
    (L : RowLaw (m*p) J (rowValue rA (1/ρ) hc) P)
    (M : RowLaw (m*p) K (rowValue rB (1/ρ) hc) P) :
    Nonempty (RowLaw (m*p) (J⊕K)
      (fun h=>if (crt hc h).1=0 then
        1-r/ρ+r*(p-ρ-1)/(p-1)*(m+1/ρ) else 1-r/ρ) P) := by
  classical
  obtain ⟨h0,h1,h2⟩ := cross_balance p m ρ r θ rA rB hp hρ hr ha
  refine ⟨changeRows (blend L M θ hθ hθ1) ?_⟩
  intro h hh
  by_cases hv : (crt hc h).2=0
  · have hu : (crt hc h).1≠0 := by
      intro he; apply hh; apply (crt hc).injective; rw [map_zero]; exact Prod.ext he hv
    simp only [rowValue,hv,hu,ite_true,ite_false]
    simpa [div_eq_mul_inv,mul_comm] using h0
  · by_cases hu : (crt hc h).1=0
    · simp only [rowValue,hv,hu,ite_true,ite_false]
      exact h2
    · simp only [rowValue,hv,hu,ite_true,ite_false]
      simpa [neg_div] using h1

/-- The normalized positive and negative laws give the exact strict
margin formula from the core arithmetic. No density approximation
or graph-specific spectral calculation is involved here. -/
theorem prime_blend (hc : m.Coprime p) (ρ : ℝ) (rA rB : ℕ) (θ r : ℝ)
    (hp : 1<(p:ℝ)) (hm : 1<(m:ℝ)) (hρ : 0<ρ) (hrρ : ρ<r) (hρp : ρ+1<p)
    (hθ : 0≤θ) (hθ1 : θ≤1)
    (hr : θ*rA+(1-θ)*rB=r)
    (ha : θ*rA*(rA-1)+(1-θ)*rB*(rB-1)=r*(p-ρ-1))
    {P : Finset ℤ}
    (L : RowLaw (m*p) J (rowValue rA (1/ρ) hc) P)
    (M : RowLaw (m*p) K (rowValue rB (1/ρ) hc) P)
    (B : RowLaw (m*p) V (fun h=>if (crt hc h).1=0 then
        -((m-1:ℝ)*p/(p-1)) else 0) P) :
    let c := r/ρ-1
    let A := (m-1:ℝ)*p/(p-1)
    let H := r*(p-ρ-1)/(p-1)*(m+1/ρ)
    Nonempty (FiniteMarginLaw (m*p) ((J⊕K)⊕V) (c*A/(A+H)) P) := by
  dsimp
  classical
  obtain ⟨U⟩ := combine_rows hc ρ rA rB θ r hp hρ hθ hθ1 hr ha L M
  let c := r/ρ-1
  let A := (m-1:ℝ)*p/(p-1)
  let H := r*(p-ρ-1)/(p-1)*(m+1/ρ)
  have hcpos : 0<c := by dsimp [c]; rw [sub_pos,one_lt_div hρ]; exact hrρ
  have hA : 0<A := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hH : 0<H := mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
  have U' : RowLaw (m*p) (J⊕K) (fun h=>if (crt hc h).1=0 then H-c else -c) P :=
    changeRows U (fun h _=>by dsimp [H,c]; split_ifs <;> ring)
  obtain ⟨W⟩ := balance (fun h=>(crt hc h).1=0) c (H-c) A hcpos hA (by linarith) U' B
  have he : A+(H-c)+c=A+H := by ring
  rw [he] at W
  exact ⟨W⟩

#print axioms combine_rows
#print axioms prime_blend
end CyclePilotCorePrimeBlend
