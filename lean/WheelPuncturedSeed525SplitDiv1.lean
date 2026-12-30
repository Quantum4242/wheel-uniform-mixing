import WheelPuncturedSeed525SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed525
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff1_0 : 2*aggregate 1 FD0=370792159942597193004017552188866889604863002218625422179292 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff1_1 : 2*aggregate 1 FD1=977577771221981678965590976334375257334252038427062333675340 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff1_2 : 2*aggregate 1 FD2=1497943617810320038980410990093036939240840328503205533314704 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_1 : aggregate 1 (fun h=>20*total D c h)=aggregate 1 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 1 (target (N:=525) 409785548323647483239857495884181112367008235228960163620 60 1 20)=244789495146614060588161273741374429283556039396371643340043200 by decide +kernel]
  linarith [ckdiff1_0,ckdiff1_1,ckdiff1_2]
private theorem cksum1_0 : 2*aggregate 1 FS0=-3169986474501045365623359041212590056628392935320745808896 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum1_1 : 2*aggregate 1 FS1=48228324806417120971940234284363779121396814815391155942960 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum1_2 : 2*aggregate 1 FS2=-38854070920694272972588126893960994605905820166544912278176 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_1 : aggregate 1 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum1_0,cksum1_1,cksum1_2]
end WheelPuncturedSeed525
