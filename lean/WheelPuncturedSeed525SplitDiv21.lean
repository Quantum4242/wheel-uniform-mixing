import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff21_0 : 2*aggregate 21 FD0=153750626877194960377068924955693629564503534870313960492300 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff21_1 : 2*aggregate 21 FD1=1249587622949214546545692261141302928211512701667879493096280 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff21_2 : 2*aggregate 21 FD2=2719652323124242483589895709254271961850489277841469810303528 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_21 : aggregate 21 (fun h=>20*total D c h)=aggregate 21 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 21 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257083061596323485085356998617899862654566286453240448248643200 by decide +kernel]
  linarith [ckdiff21_0,ckdiff21_1,ckdiff21_2]
private theorem cksum21_0 : 2*aggregate 21 FS0=1630007785189863573368451078542730773767581445439080036848 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum21_1 : 2*aggregate 21 FS1=-25652620554382115909811647520966569790617367273780173622680 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum21_2 : 2*aggregate 21 FS2=21003097954119357651563270553903499106135352055901728126128 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_21 : aggregate 21 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum21_0,cksum21_1,cksum21_2]
end WheelPuncturedSeed525
