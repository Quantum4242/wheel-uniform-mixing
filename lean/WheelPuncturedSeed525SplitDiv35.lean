import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff35_0 : 2*aggregate 35 FD0=156323647371610367383259525343748500052895192638007454836292 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 35 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff35_1 : 2*aggregate 35 FD1=1310495338236787428166222880880380428633162782534119398421460 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 35 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff35_2 : 2*aggregate 35 FD2=2636042368392546353406993653189659911762563333018568479812800 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 35 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_35 : aggregate 35 (fun h=>20*total D c h)=aggregate 35 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 35 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257328932925317673575300913115430371321986491394377824346815200 by decide +kernel]
  linarith [ckdiff35_0,ckdiff35_1,ckdiff35_2]
private theorem cksum35_0 : 2*aggregate 35 FS0=5327447811192624459471553946373235082132841378994532996772 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 35 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum35_1 : 2*aggregate 35 FS1=-121918423893331283247393808403365723859196565821970670250640 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 35 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum35_2 : 2*aggregate 35 FS2=114337421804841793140043246405799458138238830712397606320136 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 35 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_35 : aggregate 35 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum35_0,cksum35_1,cksum35_2]
end WheelPuncturedSeed525
