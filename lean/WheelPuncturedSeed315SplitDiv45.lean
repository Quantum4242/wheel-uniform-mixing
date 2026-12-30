import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff45_0 : 2*aggregate 45 FD0=9877377624638348583912471647138612540423549443988610488 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 45 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff45_1 : 2*aggregate 45 FD1=137460324182115298303726165009548457381710368755467346420 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 45 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff45_2 : 2*aggregate 45 FD2=103977913541337931067807947045981130427186327199925880384 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 45 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_45 : aggregate 45 (fun h=>20*total D c h)=aggregate 45 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 45 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16409728415385319026787708747013547726389003318520917950800 by decide +kernel]
  linarith [ckdiff45_0,ckdiff45_1,ckdiff45_2]
private theorem cksum45_0 : 2*aggregate 45 FS0=107371364656088844582434169668325650732125877792532380 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 45 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum45_1 : 2*aggregate 45 FS1=-1537389855006505629356735276139767434831830680818655480 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 45 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum45_2 : 2*aggregate 45 FS2=1200639638071273687733477313357767017405441550227192296 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 45 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_45 : aggregate 45 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum45_0,cksum45_1,cksum45_2]
end WheelPuncturedSeed315
