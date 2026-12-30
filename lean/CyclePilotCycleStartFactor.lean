import CyclePilotCoreBudgetStep
import CyclePilotStartRouting

noncomputable section
namespace CyclePilotCycleStartFactor
open CyclePilotCoreEnvelope CyclePilotSmallExcessDouble

abbrev SeedFrom := CyclePilotStartRouting.SeedFrom
  (fun n [inst : NeZero n] => Budget n 9 ∅)
abbrev Starts := CyclePilotStartRouting.Starts
  (fun n [inst : NeZero n] => Budget n 9 ∅)

theorem budget_outside_core (Z : Starts) {m : ℕ} [NeZero m]
    (ho : Odd m) (hm : 3≤m) (hc : ¬(15∣m ∨ 21∣m))
    (hex : SmallExcess m) : Budget m 9 ∅ :=
  CyclePilotStartRouting.of_starts_outside_core _ Z ho hm hc hex

#print axioms budget_outside_core
end CyclePilotCycleStartFactor
