import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff5_0 : 2*aggregate 5 FD0=12784763202537458367941734979830979862329251993101908972 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff5_1 : 2*aggregate 5 FD1=138572643889348646746078842508400194471981912639380807720 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff5_2 : 2*aggregate 5 FD2=82269441891436101330354223576761875227216555113733323216 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_5 : aggregate 5 (fun h=>20*total D c h)=aggregate 5 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 5 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16263259688693961381664962223291399388378518111980087315600 by decide +kernel]
  linarith [ckdiff5_0,ckdiff5_1,ckdiff5_2]
private theorem cksum5_0 : 2*aggregate 5 FS0=868037757978914229057175799698461969615186620978980820 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum5_1 : 2*aggregate 5 FS1=-7260491533303374686182736935949960721571981456274330740 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum5_2 : 2*aggregate 5 FS2=3504363292090564249076229524949181048195258021655311968 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_5 : aggregate 5 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum5_0,cksum5_1,cksum5_2]
end WheelPuncturedSeed315
