import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff75_0 : 2*aggregate 75 FD0=156811441197262688096807545982972008276238158047027237197116 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 75 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff75_1 : 2*aggregate 75 FD1=1217418955259202579830506160164031934870621070183350946511300 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 75 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff75_2 : 2*aggregate 75 FD2=2748741206275641262967668226174425193616278874443569945510800 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 75 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_75 : aggregate 75 (fun h=>20*total D c h)=aggregate 75 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 75 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=257525629988513024367256044713454778255922655347287725225352800 by decide +kernel]
  linarith [ckdiff75_0,ckdiff75_1,ckdiff75_2]
private theorem cksum75_0 : 2*aggregate 75 FS0=3622655407246754008858987366200756628759070158230654123676 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 75 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum75_1 : 2*aggregate 75 FS1=48678692856234853304501084553327510134956564465036191331480 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 75 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum75_2 : 2*aggregate 75 FS2=-80150363870962348018555225661197551934502298307427354339832 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 75 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_75 : aggregate 75 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum75_0,cksum75_1,cksum75_2]
end WheelPuncturedSeed525
