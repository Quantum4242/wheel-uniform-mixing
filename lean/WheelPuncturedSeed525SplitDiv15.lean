import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff15_0 : 2*aggregate 15 FD0=162662868313386519484355732037875763545490576475908112036988 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff15_1 : 2*aggregate 15 FD1=1259856321899015007488828554407107909943539554653809887019800 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff15_2 : 2*aggregate 15 FD2=2648939009187448806015533024891603006537730705802040906363736 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_15 : aggregate 15 (fun h=>20*total D c h)=aggregate 15 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 15 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=256837190267329296595413084120369353987146081512103072150471200 by decide +kernel]
  linarith [ckdiff15_0,ckdiff15_1,ckdiff15_2]
private theorem cksum15_0 : 2*aggregate 15 FS0=-32386924500258249263996747084950308659251607040472015996648 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum15_1 : 2*aggregate 15 FS1=-53829498793233057563957556771669374213198591178831260433080 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum15_2 : 2*aggregate 15 FS2=258916945553429164660729550635705101011347951657429608499584 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_15 : aggregate 15 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum15_0,cksum15_1,cksum15_2]
end WheelPuncturedSeed525
