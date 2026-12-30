import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff5_0 : 2*aggregate 5 FD0=195097703823543432804053065509563058823132936552523429161372 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff5_1 : 2*aggregate 5 FD1=1195309468623214892129254442348157125296738567677597803091960 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff5_2 : 2*aggregate 5 FD2=2497364233998281075936689928877948963009209037954570850586760 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_5 : aggregate 5 (fun h=>20*total D c h)=aggregate 5 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 5 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=255116090964369977165805682637655793315204646924141439463267200 by decide +kernel]
  linarith [ckdiff5_0,ckdiff5_1,ckdiff5_2]
private theorem cksum5_0 : 2*aggregate 5 FS0=29959407275108029007180903011591335700202403664915900342564 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum5_1 : 2*aggregate 5 FS1=-52967238340502385928412566105471920640471054439616527859360 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum5_2 : 2*aggregate 5 FS2=-116195757642045310928990338742981709432649156661955568624152 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_5 : aggregate 5 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum5_0,cksum5_1,cksum5_2]
end WheelPuncturedSeed525
