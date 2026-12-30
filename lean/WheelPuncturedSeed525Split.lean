import WheelPuncturedSeed525SplitDiv1
import WheelPuncturedSeed525SplitDiv3
import WheelPuncturedSeed525SplitDiv5
import WheelPuncturedSeed525SplitDiv7
import WheelPuncturedSeed525SplitDiv15
import WheelPuncturedSeed525SplitDiv21
import WheelPuncturedSeed525SplitDiv25
import WheelPuncturedSeed525SplitDiv35
import WheelPuncturedSeed525SplitDiv75
import WheelPuncturedSeed525SplitDiv105
import WheelPuncturedSeed525SplitDiv175
import WheelPuncturedSeed525SplitDiv525

noncomputable section
namespace WheelPuncturedSeed525
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
private theorem diffCert (v:ℕ) (hv:v∈(525:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [show (525:ℕ).divisors={1,3,5,7,15,21,25,35,75,105,175,525} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff_1
  · exact diff_3
  · exact diff_5
  · exact diff_7
  · exact diff_15
  · exact diff_21
  · exact diff_25
  · exact diff_35
  · exact diff_75
  · exact diff_105
  · exact diff_175
  · exact diff_525
private theorem sumCert (v:ℕ) (hv:v∈(525:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (525:ℕ).divisors={1,3,5,7,15,21,25,35,75,105,175,525} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum_1
  · exact sum_3
  · exact sum_5
  · exact sum_7
  · exact sum_15
  · exact sum_21
  · exact sum_25
  · exact sum_35
  · exact sum_75
  · exact sum_105
  · exact sum_175
  · exact sum_525
def law : WheelPuncturedLaw.Law 525 (Sigma J) (1/20) := by
  have R' : Raw 525 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((409785548323647483239857495884181112367008235228960163620:ℂ)*Fintype.card (UnitIndex 525)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((409785548323647483239857495884181112367008235228960163620:ℂ)*Fintype.card (UnitIndex 525)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 409785548323647483239857495884181112367008235228960163620 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 409785548323647483239857495884181112367008235228960163620 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed525
