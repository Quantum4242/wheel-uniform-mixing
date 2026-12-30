import WheelPuncturedSeed315SplitDiv1
import WheelPuncturedSeed315SplitDiv3
import WheelPuncturedSeed315SplitDiv5
import WheelPuncturedSeed315SplitDiv7
import WheelPuncturedSeed315SplitDiv9
import WheelPuncturedSeed315SplitDiv15
import WheelPuncturedSeed315SplitDiv21
import WheelPuncturedSeed315SplitDiv35
import WheelPuncturedSeed315SplitDiv45
import WheelPuncturedSeed315SplitDiv63
import WheelPuncturedSeed315SplitDiv105
import WheelPuncturedSeed315SplitDiv315

noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
private theorem diffCert (v:ℕ) (hv:v∈(315:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [show (315:ℕ).divisors={1,3,5,7,9,15,21,35,45,63,105,315} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff_1
  · exact diff_3
  · exact diff_5
  · exact diff_7
  · exact diff_9
  · exact diff_15
  · exact diff_21
  · exact diff_35
  · exact diff_45
  · exact diff_63
  · exact diff_105
  · exact diff_315
private theorem sumCert (v:ℕ) (hv:v∈(315:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (315:ℕ).divisors={1,3,5,7,9,15,21,35,45,63,105,315} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum_1
  · exact sum_3
  · exact sum_5
  · exact sum_7
  · exact sum_9
  · exact sum_15
  · exact sum_21
  · exact sum_35
  · exact sum_45
  · exact sum_63
  · exact sum_105
  · exact sum_315
def law : WheelPuncturedLaw.Law 315 (Sigma J) (1/20) := by
  have R' : Raw 315 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 43591882943856442000817417774448910122168216232390070 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 43591882943856442000817417774448910122168216232390070 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed315
