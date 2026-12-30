import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff15_0 : 2*aggregate 15 FD0=10303190628552623286812513623335019867766569559085640136 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff15_1 : 2*aggregate 15 FD1=137903663477394856491508751018658646246082870971873504740 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff15_2 : 2*aggregate 15 FD2=100158684730060024799454859359259718135828777816952159336 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_15 : aggregate 15 (fun h=>20*total D c h)=aggregate 15 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 15 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16373111233712479615507022116083010641886382016885710292000 by decide +kernel]
  linarith [ckdiff15_0,ckdiff15_1,ckdiff15_2]
private theorem cksum15_0 : 2*aggregate 15 FS0=643650113247800958216213570020117509903217691533786348 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum15_1 : 2*aggregate 15 FS1=-1878615088160753256672606975512550501111092662910293900 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum15_2 : 2*aggregate 15 FS2=-1607562573693901841290153049505644458085994953710365408 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_15 : aggregate 15 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum15_0,cksum15_1,cksum15_2]
end WheelPuncturedSeed315
