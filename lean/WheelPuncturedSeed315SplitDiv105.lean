import WheelPuncturedSeed315SplitData
import WheelPuncturedHistogram
noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd WheelPuncturedTwirl WheelPuncturedAggregate WheelPuncturedBuckets WheelPuncturedHistogram
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000
private theorem ckdiff105_0 : 2*aggregate 105 FD0=10506680879569396126427401997659891527321227200043792880 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 105 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff105_1 : 2*aggregate 105 FD1=132263722373650842323650375402546786545034713489759168100 := by
  unfold FD1 t1
  rw [←histPunctQD_eq (Q:=11) 105 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff105_2 : 2*aggregate 105 FD2=106647257220039503910413236076572816278397454420360072352 := by
  unfold FD2 t2
  rw [←histPunctQD_eq (Q:=13) 105 (by decide) 4 data2 W2]
  decide +kernel
theorem diff_105 : aggregate 105 (fun h=>20*total D c h)=aggregate 105 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 105 (target (N:=315) 43591882943856442000817417774448910122168216232390070 60 1 20)=16420190467291844572867904927279415464818323690416691567600 by decide +kernel]
  linarith [ckdiff105_0,ckdiff105_1,ckdiff105_2]
private theorem cksum105_0 : 2*aggregate 105 FS0=211866321098526602733921307942401895506614587520808372 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 105 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum105_1 : 2*aggregate 105 FS1=-1603453119064127262325278683572805600413776846981306240 := by
  unfold FS1 t1
  rw [←histPunctQS_eq (Q:=11) 105 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum105_2 : 2*aggregate 105 FS2=652945816285793098386806572632955347456844691252717256 := by
  unfold FS2 t2
  rw [←histPunctQS_eq (Q:=13) 105 (by decide) 4 data2 W2]
  decide +kernel
theorem sum_105 : aggregate 105 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum105_0,cksum105_1,cksum105_2]
end WheelPuncturedSeed315
