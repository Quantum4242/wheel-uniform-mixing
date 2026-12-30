import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff175_0 : 2*aggregate 175 FD0=136649353949852270409010573013811492576619432451687444825184 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 175 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff175_1 : 2*aggregate 175 FD1=1285164270377735611302810055198153774876147596338974147748140 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 175 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff175_2 : 2*aggregate 175 FD2=2790386322249817639247236705928686149146721036157959867043560 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 175 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_175 : aggregate 175 (fun h=>20*total D c h)=aggregate 175 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 175 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257623978520110699763233610512466981722890737323742675664621600 by decide +kernel]
  linarith [ckdiff175_0,ckdiff175_1,ckdiff175_2]
private theorem cksum175_0 : 2*aggregate 175 FS0=2908112473551776239015012521052233090509676784760122484496 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 175 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum175_1 : 2*aggregate 175 FS1=-20769318951639697337518421262219678224612222478757204459020 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 175 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum175_2 : 2*aggregate 175 FS2=7474507900656979370932030388350215326476606265947910443848 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 175 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_175 : aggregate 175 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum175_0,cksum175_1,cksum175_2]
end WheelPuncturedSeed525
