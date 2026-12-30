import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff21_0 : 2*aggregate 21 FD0=10722740034055242264742065277874665230180602153976144916 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff21_1 : 2*aggregate 21 FD1=127479469114082965646744348595638274240247048116798968820 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff21_2 : 2*aggregate 21 FD2=110464283090214346328000717747622324521227180830571782264 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_21 : aggregate 21 (fun h=>20*total D c h)=aggregate 21 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 21 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16388804311572267934627316386481812249530362574729370717200 by decide +kernel]
  linarith [ckdiff21_0,ckdiff21_1,ckdiff21_2]
private theorem cksum21_0 : 2*aggregate 21 FS0=-784345621885451689340550463098874581427480432328798948 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum21_1 : 2*aggregate 21 FS1=9715365286785498667607971562158431861497531577157945900 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum21_2 : 2*aggregate 21 FS2=-6952364612829888265086263095996870745232155298616741392 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_21 : aggregate 21 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum21_0,cksum21_1,cksum21_2]
end WheelPuncturedSeed315
