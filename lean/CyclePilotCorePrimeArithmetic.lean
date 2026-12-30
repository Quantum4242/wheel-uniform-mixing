import CyclePilotCorePrimeStep
import CyclePilotCoreRecurrenceIdentity

/-! Bridge the actual real-phase margin to the exact rational budget
recurrence, so induction can use the existing audited arithmetic. -/
namespace CyclePilotCoreEnvelope

theorem actual_margin_reciprocal (p m ρ μ : ℚ)
    (hp : 1<p) (hm : 1<m) (hρ : 0<ρ) (hgap : 0<p-μ-ρ) :
    let r : ℝ := (p:ℝ)-μ
    let c : ℝ := r/ρ-1
    let A : ℝ := ((m:ℝ)-1)*p/((p:ℝ)-1)
    let H : ℝ := r*((p:ℝ)-ρ-1)/((p:ℝ)-1)*((m:ℝ)+1/(ρ:ℝ))
    c*A/(A+H)=1/(nextReciprocal p m ρ μ:ℝ) := by
  have he := congrArg (fun z : ℚ=>(z:ℝ)) (recurrence_identity p m ρ μ hp hm hρ hgap)
  dsimp at he ⊢
  push_cast at he
  rw [← he,one_div_div]
  have hρ0 : (ρ:ℝ)≠0 := by exact_mod_cast hρ.ne'
  have hc : ((p:ℝ)-μ)/ρ-1=((p:ℝ)-μ-ρ)/ρ := by field_simp
  rw [hc]

#print axioms actual_margin_reciprocal
end CyclePilotCoreEnvelope
