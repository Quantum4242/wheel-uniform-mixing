import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff3_0 : 2*aggregate 3 FD0=11410508371161497298170318971744828664851528196266156952 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff3_1 : 2*aggregate 3 FD1=119237491634158936476666169256561037642896583790294636880 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff3_2 : 2*aggregate 3 FD2=111520122685549155395436729671653545536828014415538780816 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_3 : aggregate 3 (fun h=>20*total D c h)=aggregate 3 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 3 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16153408143675443147822902330499788134870654207074464339200 by decide +kernel]
  linarith [ckdiff3_0,ckdiff3_1,ckdiff3_2]
private theorem cksum3_0 : 2*aggregate 3 FS0=-1290682814585085261335275601253817608093036071055091012 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum3_1 : 2*aggregate 3 FS1=12307783732357844588904258531960550766981220788002765740 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum3_2 : 2*aggregate 3 FS2=-7025243591318901938673456630829755271819248519272772816 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_3 : aggregate 3 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum3_0,cksum3_1,cksum3_2]
end WheelPuncturedSeed315
