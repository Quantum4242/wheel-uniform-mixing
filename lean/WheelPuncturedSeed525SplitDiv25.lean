import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff25_0 : 2*aggregate 25 FD0=143666274639582660790938743271950672033756813393422425032220 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 25 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff25_1 : 2*aggregate 25 FD1=1162496318701518767835585396150793173784885656794470970143840 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 25 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff25_2 : 2*aggregate 25 FD2=2886634972279104723478356353325585481686283700080008259392312 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 25 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_25 : aggregate 25 (fun h=>20*total D c h)=aggregate 25 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 25 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257181410127921160481334564416912066121534368429695398687912000 by decide +kernel]
  linarith [ckdiff25_0,ckdiff25_1,ckdiff25_2]
private theorem cksum25_0 : 2*aggregate 25 FS0=22418338476386624982773316681396796991654638513875040598424 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 25 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum25_1 : 2*aggregate 25 FS1=13081879129343716681778229407345621559190683101697410505500 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 25 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum25_2 : 2*aggregate 25 FS2=-150208285813532209914773775377195527820956650805287136197144 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 25 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_25 : aggregate 25 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum25_0,cksum25_1,cksum25_2]
end WheelPuncturedSeed525
