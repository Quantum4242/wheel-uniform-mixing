import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff7_0 : 2*aggregate 7 FD0=223913223262800904825623406146600897430895725842762180564468 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff7_1 : 2*aggregate 7 FD1=1049393224056597300169049810703671259700053130928514473600820 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff7_2 : 2*aggregate 7 FD2=2514322890582328663556148312880935490123867122780280903447872 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_7 : aggregate 7 (fun h=>20*total D c h)=aggregate 7 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 7 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=255853704951352542635637426130247319317465261747553567757783200 by decide +kernel]
  linarith [ckdiff7_0,ckdiff7_1,ckdiff7_2]
private theorem cksum7_0 : 2*aggregate 7 FS0=23660703366823206255592097541699768993473649564429963242352 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum7_1 : 2*aggregate 7 FS1=50241321005329940833646451314204306004376857208821949566880 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum7_2 : 2*aggregate 7 FS2=-202253805407335166533928326827243781166094126037166118934368 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_7 : aggregate 7 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum7_0,cksum7_1,cksum7_2]
end WheelPuncturedSeed525
