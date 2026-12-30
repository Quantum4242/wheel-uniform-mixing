import CyclePilotCoreMean

namespace CyclePilotCoreEnvelope

/-- Algebra of the two-law balance, once the phase-row values are established.
The positive law gives cross -c and pure P, and the negative law gives
cross 0 and pure -A. Both combined rows equal the same negative value. -/
theorem balance_rows (A c P : ℚ) (h : A+P+c≠0) :
    let w := A/(A+P+c)
    w*(-c)+(1-w)*0 = -(c*A/(A+P+c)) ∧
    w*P+(1-w)*(-A) = -(c*A/(A+P+c)) := by
  dsimp
  constructor <;> field_simp <;> ring

theorem balance_weight (A H : ℚ) (hA : 0<A) (hH : 0<H) :
    0<A/(A+H) ∧ A/(A+H)<1 := by
  have h : 0<A+H := by linarith
  exact ⟨div_pos hA h,(div_lt_iff₀ h).2 (by linarith)⟩

/-- The actual two-law normalization gives precisely the reciprocal
formula used in the bounded-budget induction, without empirical fitting. -/
theorem recurrence_identity (p m ρ μ : ℚ) (hp : 1<p) (hm : 1<m)
    (hρ : 0<ρ) (hgap : 0<p-μ-ρ) :
    let R := p-μ
    let A := (m-1)*p/(p-1)
    let c := (R-ρ)/ρ
    let H := R*(p-ρ-1)/(p-1)*(m+1/ρ)
    (A+H)/(c*A) = nextReciprocal p m ρ μ := by
  dsimp [nextReciprocal]
  have hp0 : p≠0 := by linarith
  have hp1 : p-1≠0 := by linarith
  have hm1 : m-1≠0 := by linarith
  have hρ0 : ρ≠0 := hρ.ne'
  have hg : p-μ-ρ≠0 := hgap.ne'
  field_simp
  ring

theorem alpha_identity (p ρ μ V : ℚ) (hp : 1<p) (hR : 0<p-μ)
    (hmean : μ-ρ = V/(p-μ)) :
    ((p-μ)*(p-μ-1)+V)/(p-1) = (p-μ)*(p-ρ-1)/(p-1) := by
  have hv := (eq_div_iff hR.ne').mp hmean
  apply congrArg (fun z : ℚ=>z/(p-1))
  nlinarith only [hv]

#print axioms balance_rows
#print axioms balance_weight
#print axioms recurrence_identity
#print axioms alpha_identity
end CyclePilotCoreEnvelope
