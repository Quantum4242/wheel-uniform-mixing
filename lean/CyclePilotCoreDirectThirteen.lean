import CyclePilotCoreEnvelope

namespace CyclePilotCoreEnvelope

/-- For a sixth-root core seed with m≥45, introducing 13 by the
ordinary three-exception law already fits the small-core initial budget.
The required distinguished tenth moment is zero since 6∤10. -/
theorem directThirteenSmall (m : ℚ) (hm : 45≤m) :
    (3*(m-1)*13+(3*m+1)*10*9)/((m-1)*13*7)<7/2 := by
  apply (div_lt_iff₀ (show 0<(m-1)*13*7 by nlinarith)).2
  linarith

/-- The same direct step fits the sharper large core105 budget,
including m=105,315,525. -/
theorem directThirteenLarge (m : ℚ) (hm : 105≤m) :
    (3*(m-1)*13+(3*m+1)*10*9)/((m-1)*13*7)<86/25 := by
  apply (div_lt_iff₀ (show 0<(m-1)*13*7 by nlinarith)).2
  linarith

theorem sixth_tenth_nondivisibility : ¬(6:ℤ)∣10 := by decide

#print axioms directThirteenSmall
#print axioms directThirteenLarge
#print axioms sixth_tenth_nondivisibility
end CyclePilotCoreEnvelope
