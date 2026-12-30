import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff315_0 : 2*aggregate 315 FD0=9987195412053520341199615026458940287021597797251798464 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 315 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff315_1 : 2*aggregate 315 FD1=135711669173686278032165721879920533002281731405523765200 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 315 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff315_2 : 2*aggregate 315 FD2=105731254384157491232363503933588705355792013057152258496 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 315 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_315 : aggregate 315 (fun h=>20*total D c h)=aggregate 315 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 315 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16425421493245107345908003017412349334032983876364578376000 by decide +kernel]
  linarith [ckdiff315_0,ckdiff315_1,ckdiff315_2]
private theorem cksum315_0 : 2*aggregate 315 FS0=70622107032842200911307102647467298502204862506936124 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 315 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum315_1 : 2*aggregate 315 FS1=-534484373021375754108426227857601866804592282327102080 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 315 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum315_2 : 2*aggregate 315 FS2=217648605428597699462268857544318449152281563750905752 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 315 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_315 : aggregate 315 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum315_0,cksum315_1,cksum315_2]
end WheelPuncturedSeed315
