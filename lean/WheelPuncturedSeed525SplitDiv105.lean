import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff105_0 : 2*aggregate 105 FD0=154957243903759076141802427535849202486341115986416800215920 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 105 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff105_1 : 2*aggregate 105 FD1=1245873407265225950159386992883118133932816046019999506783360 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 105 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff105_2 : 2*aggregate 105 FD2=2726704532945411644262817595584380624150707975567803799464192 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 105 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_105 : aggregate 105 (fun h=>20*total D c h)=aggregate 105 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 105 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257574804254311862065244827612960879989406696335515200444987200 by decide +kernel]
  linarith [ckdiff105_0,ckdiff105_1,ckdiff105_2]
private theorem cksum105_0 : 2*aggregate 105 FS0=-6746556094452954599144895483036244022628755218575452951312 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 105 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum105_1 : 2*aggregate 105 FS1=-56775671450258111182524459277754678851412551621703514274540 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 105 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum105_2 : 2*aggregate 105 FS2=108610142307027461013898724031523078757467593257496934837320 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 105 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_105 : aggregate 105 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum105_0,cksum105_1,cksum105_2]
end WheelPuncturedSeed525
