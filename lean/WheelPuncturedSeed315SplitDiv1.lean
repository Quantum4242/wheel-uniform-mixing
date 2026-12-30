import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff1_0 : 2*aggregate 1 FD0=18832846128753485853170120770694471300291029076780709540 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff1_1 : 2*aggregate 1 FD1=109553220307608701354268994169993664632116639831884685720 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff1_2 : 2*aggregate 1 FD2=67622067230005682828108539702675411986340551391981109040 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_1 : aggregate 1 (fun h=>20*total D c h)=aggregate 1 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 1 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=15604150418582851978612602866541731867331334682546349457200 by decide +kernel]
  linarith [ckdiff1_0,ckdiff1_1,ckdiff1_2]
private theorem cksum1_0 : 2*aggregate 1 FS0=-3292921349917117746601583003398722804593918291883700212 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum1_1 : 2*aggregate 1 FS1=8590090004770362035337389080932520157967032780400419960 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum1_2 : 2*aggregate 1 FS2=9449420093778272037204631123273312638003070414821697320 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_1 : aggregate 1 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum1_0,cksum1_1,cksum1_2]
end WheelPuncturedSeed315
