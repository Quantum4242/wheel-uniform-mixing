import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff525_0 : 2*aggregate 525 FD0=147120295376235556807239109082877263350214106295450209522400 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 525 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff525_1 : 2*aggregate 525 FD1=1236079005383111864023694978128727477020734779906243415157600 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 525 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff525_2 : 2*aggregate 525 FD2=2787446477001043171552579239987725116601329192579209662361600 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 525 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_525 : aggregate 525 (fun h=>20*total D c h)=aggregate 525 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 525 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257673152785909537461222393411973083456374778311970150884256000 by decide +kernel]
  linarith [ckdiff525_0,ckdiff525_1,ckdiff525_2]
private theorem cksum525_0 : 2*aggregate 525 FS0=969370824517258746338337507017411030169892261586707494832 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 525 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum525_1 : 2*aggregate 525 FS1=-6923106317213232445839473754073226074870740826252401486340 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 525 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum525_2 : 2*aggregate 525 FS2=2491502633552326456977343462783405108825535421982636814616 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 525 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_525 : aggregate 525 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum525_0,cksum525_1,cksum525_2]
end WheelPuncturedSeed525
