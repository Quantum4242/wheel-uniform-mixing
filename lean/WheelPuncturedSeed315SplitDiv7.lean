import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff7_0 : 2*aggregate 7 FD0=12522969186829246646967397560961934712310193333666727544 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff7_1 : 2*aggregate 7 FD1=124583304652571443149271644171834850313112226338916492260 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff7_2 : 2*aggregate 7 FD2=101568997741405315119586542317782655576613364101521215848 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_7 : aggregate 7 (fun h=>20*total D c h)=aggregate 7 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 7 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16310338922273326339025845034487804211310459785511068591200 by decide +kernel]
  linarith [ckdiff7_0,ckdiff7_1,ckdiff7_2]
private theorem cksum7_0 : 2*aggregate 7 FS0=-18984209025338303424388296903061295096107763325938528 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum7_1 : 2*aggregate 7 FS1=-2438966113600572132005245052992268558715995220346951500 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum7_2 : 2*aggregate 7 FS2=3040664590472716378952623845009090041035840844371972968 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_7 : aggregate 7 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum7_0,cksum7_1,cksum7_2]
end WheelPuncturedSeed315
