import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff35_0 : 2*aggregate 35 FD0=11204820059448620531466567237980259630952286661923668932 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 35 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff35_1 : 2*aggregate 35 FD1=131089729250568807961272669195203422058381039669441305020 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 35 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff35_2 : 2*aggregate 35 FD2=103553352331266832332625606675486612887715895076589043232 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 35 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_35 : aggregate 35 (fun h=>20*total D c h)=aggregate 35 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 35 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16404497389432056253747610656880613857174343132573031142400 by decide +kernel]
  linarith [ckdiff35_0,ckdiff35_1,ckdiff35_2]
private theorem cksum35_0 : 2*aggregate 35 FS0=663622951857329988194310611548067450228222541622285680 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 35 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum35_1 : 2*aggregate 35 FS1=-1255746827720724255504653548533048573953842521198035180 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 35 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum35_2 : 2*aggregate 35 FS2=-2474841517879110822560279411048746412624724224296071864 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 35 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_35 : aggregate 35 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum35_0,cksum35_1,cksum35_2]
end WheelPuncturedSeed315
