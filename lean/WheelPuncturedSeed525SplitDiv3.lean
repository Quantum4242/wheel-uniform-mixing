import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff3_0 : 2*aggregate 3 FD0=188523480621569266159370059821103769529532226037873140669920 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff3_1 : 2*aggregate 3 FD1=1267966253311748776476204669767131796758291204232852513879380 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff3_2 : 2*aggregate 3 FD2=2415199445524699025996299660451663879578121445416934274846488 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_3 : aggregate 3 (fun h=>20*total D c h)=aggregate 3 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 3 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=253394991661410657736198281154942232643263212336179806776063200 by decide +kernel]
  linarith [ckdiff3_0,ckdiff3_1,ckdiff3_2]
private theorem cksum3_0 : 2*aggregate 3 FS0=-25917670977651485474905863993555042478411595957772150194012 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum3_1 : 2*aggregate 3 FS1=-174788007154346072398877467974255204998902437115316028249820 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum3_2 : 2*aggregate 3 FS2=365251634451124199728088145530436500869152500285012135063856 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_3 : aggregate 3 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum3_0,cksum3_1,cksum3_2]
end WheelPuncturedSeed525
