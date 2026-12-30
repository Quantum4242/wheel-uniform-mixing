import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff9_0 : 2*aggregate 9 FD0=8659115156666637129193360205015689186310640301973781124 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 9 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff9_1 : 2*aggregate 9 FD1=136679173924439346207178347412763373936698047944739680160 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 9 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff9_2 : 2*aggregate 9 FD2=110760181391465765860752531577639287305773714959479749728 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 9 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_9 : aggregate 9 (fun h=>20*total D c h)=aggregate 9 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 9 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16336494052039640204226335485152473557383760715250502633200 by decide +kernel]
  linarith [ckdiff9_0,ckdiff9_1,ckdiff9_2]
private theorem cksum9_0 : 2*aggregate 9 FS0=496212187633491134170932961617704638084548265200113272 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 9 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum9_1 : 2*aggregate 9 FS1=-2282113947639683763794276573241255101733060600795119280 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 9 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum9_2 : 2*aggregate 9 FS2=-238736388633326288472465881816721706427616870246536496 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 9 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_9 : aggregate 9 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum9_0,cksum9_1,cksum9_2]
end WheelPuncturedSeed315
