import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff63_0 : 2*aggregate 63 FD0=9132070527351474248208176138399897217157804171574468324 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 63 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff63_1 : 2*aggregate 63 FD1=133998663259686391576813753212088899777836379368279313040 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 63 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff63_2 : 2*aggregate 63 FD2=112708369751039120615130576058023568875722789817994109592 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 63 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_63 : aggregate 63 (fun h=>20*total D c h)=aggregate 63 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 63 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16414959441338581799827806837146481595603663504468804759200 by decide +kernel]
  linarith [ckdiff63_0,ckdiff63_1,ckdiff63_2]
private theorem cksum63_0 : 2*aggregate 63 FS0=2262668853883932046285929664816534817848291945304720 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 63 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum63_1 : 2*aggregate 63 FS1=1517371013049710859892146371974177369311010662308821100 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 63 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum63_2 : 2*aggregate 63 FS2=-1834421228782956624148291224357912052080302546442413640 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 63 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_63 : aggregate 63 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum63_0,cksum63_1,cksum63_2]
end WheelPuncturedSeed315
