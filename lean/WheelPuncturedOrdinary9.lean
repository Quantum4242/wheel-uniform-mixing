import WheelPuncturedAllRouting
import CyclePilotCorePhysicalAll
import CyclePilotOutsideCoreAll

noncomputable section
namespace WheelPuncturedOrdinary9
open WheelPuncturedAllRouting

theorem ordinary9 : Ordinary9 := by
  intro a _ ho ha
  by_cases hc:15∣a∨21∣a
  · have h3:3∣a := hc.elim (dvd_trans (by decide)) (dvd_trans (by decide))
    have h57:5∣a∨7∣a := hc.imp (dvd_trans (by decide)) (dvd_trans (by decide))
    exact CyclePilotCoreEnvelope.margin_core ho h3 h57
  · exact CyclePilotCycleStartFactor.margin_outside_core ho ha hc

#print axioms ordinary9
end WheelPuncturedOrdinary9
