import WheelPuncturedBuckets
import WheelPuncturedSixthRaw
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed105
open scoped BigOperators
open Finset CyclePilotPackedOdd CyclePilotCorePacked WheelPuncturedBuckets CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def data0 : Fin 9→ℕ := ![0x220049142175d25352349144d29436a69a709844,0x3ae92ccad08e9449748b0a4290c14ab3226cd422,0x16996da16316b15a013a83ac98656940d1818b20,0x54548d5b5b149445894465159ae585a80564a562,0x5a1501a11169ab5c148aa268b1196eb9514c302a,0x56d28d2622543b410db42a12b40914236174c022,0x54642e014468a4908c909d81c2ab35196016d8d2,0x48971b051b490a32686a5b6a46a40474bb60858,0x372d0694cd20465070ab40602a1c04ba4531a108]
def t0 (a:Fin 9) (j:ZMod 105) : ZMod 6 := label 3 (data0 a) j
def W0 (a:Fin 9) : ℤ := ([20957098596113899119320074655, 30708863153729068898785372749, 61007729573092144906356121686, 43222001377796203620184440485, 1817194919706168228288789584, 20330878081995920668221740033, 11272218360275638998955317309, 57967825378361096751618017667, 54748735607350827656630875573]:List ℤ)[a.val]!
private theorem sym0 (a:Fin 9) (j:ZMod 105) : t0 a (-j)=t0 a j := by simp [t0,label,distance_reflect]
private theorem nonneg0 : ∀ a:Fin 9,0≤W0 a := by decide +kernel
private theorem fibre0_3 (a:Fin 9) (j:ZMod 105) :
    ∑ l:Fin 3,t0 a (j+(l:ℕ) • (35:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=6) 3 (data0 a) 3
  have h : ∀ a:Fin 9,∀ j:Fin 105,rawFibre 105 6 3 (data0 a) 3 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibre0_5 (a:Fin 9) (j:ZMod 105) :
    ∑ l:Fin 5,t0 a (j+(l:ℕ) • (21:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=6) 3 (data0 a) 5
  have h : ∀ a:Fin 9,∀ j:Fin 105,rawFibre 105 6 3 (data0 a) 5 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibre0_7 (a:Fin 9) (j:ZMod 105) :
    ∑ l:Fin 7,t0 a (j+(l:ℕ) • (15:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=6) 3 (data0 a) 7
  have h : ∀ a:Fin 9,∀ j:Fin 105,rawFibre 105 6 3 (data0 a) 7 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibres0 (a:Fin 9) (p:ℕ) (hp:p.Prime) (hd:p∣105) (j:ZMod 105) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((105/p:ℕ):ZMod 105))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<105) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl|rfl
  · exact fibre0_3 a j
  · exact fibre0_5 a j
  · exact fibre0_7 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/1071386717845585043170830417570
def R0 : Raw 105 (TwirlIndex 105 (Fin 9) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 1071386717845585043170830417570 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
instance : Nonempty (NonzeroScalar 11) := ⟨⟨1,by decide⟩⟩
def data1 : Fin 4→ℕ := ![0x164a725a99469a50a7503615895a7203023737947a284a0163078,0x5278a25a48270733a014681a2865a639484210593771675a72400,0x5550a7291a1a7133642918009a8a49a3061506826532211427a33,0x2595a37744a772041a06919a51345a40806365689a046756821a2]
def t1 (a:Fin 4) (j:ZMod 105) : ZMod 11 := label 4 (data1 a) j
def W1 (a:Fin 4) : ℤ := ([17076348881394598514260223370, 104431292770341798964477354515, 139350358851158964329816077875, 168111386777874798302278304655]:List ℤ)[a.val]!
private theorem sym1 (a:Fin 4) (j:ZMod 105) : t1 a (-j)=t1 a j := by simp [t1,label,distance_reflect]
private theorem nonneg1 : ∀ a:Fin 4,0≤W1 a := by decide +kernel
private theorem fibre1_3 (a:Fin 4) (j:ZMod 105) :
    ∑ l:Fin 3,t1 a (j+(l:ℕ) • (35:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=11) 4 (data1 a) 3
  have h : ∀ a:Fin 4,∀ j:Fin 105,rawFibre 105 11 4 (data1 a) 3 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibre1_5 (a:Fin 4) (j:ZMod 105) :
    ∑ l:Fin 5,t1 a (j+(l:ℕ) • (21:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=11) 4 (data1 a) 5
  have h : ∀ a:Fin 4,∀ j:Fin 105,rawFibre 105 11 4 (data1 a) 5 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibre1_7 (a:Fin 4) (j:ZMod 105) :
    ∑ l:Fin 7,t1 a (j+(l:ℕ) • (15:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=11) 4 (data1 a) 7
  have h : ∀ a:Fin 4,∀ j:Fin 105,rawFibre 105 11 4 (data1 a) 7 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibres1 (a:Fin 4) (p:ℕ) (hp:p.Prime) (hd:p∣105) (j:ZMod 105) :
    ∑ l:Fin p,t1 a (j+(l:ℕ) • ((105/p:ℕ):ZMod 105))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<105) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl|rfl
  · exact fibre1_3 a j
  · exact fibre1_5 a j
  · exact fibre1_7 a j
def FD1 := weightedPunct (scalarKernel id) t1 W1
def FS1 := weightedPunct (scalarKernel Neg.neg) t1 W1
def μ1 : ℝ := ((∑ a,W1 a:ℤ):ℝ)/1071386717845585043170830417570
def R1 : Raw 105 (TwirlIndex 105 (Fin 4) (NonzeroScalar 11)) μ1
    (fun h=>(orbitSum FD1 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*10))
    (fun h=>(orbitSum FS1 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*10)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t1 W1 1071386717845585043170830417570 10 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym1 fibres1 nonneg1
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
instance : Nonempty (NonzeroScalar 13) := ⟨⟨1,by decide⟩⟩
def data2 : Fin 3→ℕ := ![0x72c3b941451150518ac9867a43703b29c39a821066c2582170366,0x97816c05456352a12843a88949c72312a5b618a6bb1ac3103697a,0xc324b86825a15a1184c94792ca427737b968102cb037b4ac98365]
def t2 (a:Fin 3) (j:ZMod 105) : ZMod 13 := label 4 (data2 a) j
def W2 (a:Fin 3) : ℤ := ([266707720982676167541113791068, 56731715562107758034612150280, 16945348971609988635911766066]:List ℤ)[a.val]!
private theorem sym2 (a:Fin 3) (j:ZMod 105) : t2 a (-j)=t2 a j := by simp [t2,label,distance_reflect]
private theorem nonneg2 : ∀ a:Fin 3,0≤W2 a := by decide +kernel
private theorem fibre2_3 (a:Fin 3) (j:ZMod 105) :
    ∑ l:Fin 3,t2 a (j+(l:ℕ) • (35:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=13) 4 (data2 a) 3
  have h : ∀ a:Fin 3,∀ j:Fin 105,rawFibre 105 13 4 (data2 a) 3 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibre2_5 (a:Fin 3) (j:ZMod 105) :
    ∑ l:Fin 5,t2 a (j+(l:ℕ) • (21:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=13) 4 (data2 a) 5
  have h : ∀ a:Fin 3,∀ j:Fin 105,rawFibre 105 13 4 (data2 a) 5 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibre2_7 (a:Fin 3) (j:ZMod 105) :
    ∑ l:Fin 7,t2 a (j+(l:ℕ) • (15:ZMod 105))=0 := by
  apply fibre_from_raw (N:=105) (Q:=13) 4 (data2 a) 7
  have h : ∀ a:Fin 3,∀ j:Fin 105,rawFibre 105 13 4 (data2 a) 7 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibres2 (a:Fin 3) (p:ℕ) (hp:p.Prime) (hd:p∣105) (j:ZMod 105) :
    ∑ l:Fin p,t2 a (j+(l:ℕ) • ((105/p:ℕ):ZMod 105))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<105) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl|rfl
  · exact fibre2_3 a j
  · exact fibre2_5 a j
  · exact fibre2_7 a j
def FD2 := weightedPunct (scalarKernel id) t2 W2
def FS2 := weightedPunct (scalarKernel Neg.neg) t2 W2
def μ2 : ℝ := ((∑ a,W2 a:ℤ):ℝ)/1071386717845585043170830417570
def R2 : Raw 105 (TwirlIndex 105 (Fin 3) (NonzeroScalar 13)) μ2
    (fun h=>(orbitSum FD2 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*12))
    (fun h=>(orbitSum FS2 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*12)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t2 W2 1071386717845585043170830417570 12 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym2 fibres2 nonneg2
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
def J (i:Fin 3) : Type :=
  match i.val with
  | 0 => TwirlIndex 105 (Fin 9) (Fin 2)
  | 1 => TwirlIndex 105 (Fin 4) (NonzeroScalar 11)
  | _ => TwirlIndex 105 (Fin 3) (NonzeroScalar 13)
instance (i:Fin 3) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 105 (Fin 9) (Fin 2)); infer_instance
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Fintype (TwirlIndex 105 (Fin 4) (NonzeroScalar 11)); infer_instance
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fintype (TwirlIndex 105 (Fin 3) (NonzeroScalar 13)); infer_instance
      · exact Fin.elim0 j
def μ (i:Fin 3) : ℝ :=
  match i.val with
  | 0 => μ0
  | 1 => μ1
  | _ => μ2
def D (i:Fin 3) : ZMod 105→ℤ :=
  match i.val with
  | 0 => FD0
  | 1 => FD1
  | _ => FD2
def S (i:Fin 3) : ZMod 105→ℤ :=
  match i.val with
  | 0 => FS0
  | 1 => FS1
  | _ => FS2
def scale (i:Fin 3) : ℤ :=
  match i.val with
  | 0 => 2
  | 1 => 10
  | _ => 12
def c (i:Fin 3) : ℤ :=
  match i.val with
  | 0 => 30
  | 1 => 6
  | _ => 5
def R (i:Fin 3) : Raw 105 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 105 (TwirlIndex 105 (Fin 9) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*2)); exact R0
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Raw 105 (TwirlIndex 105 (Fin 4) (NonzeroScalar 11)) μ1 (fun h=>(orbitSum FD1 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*10)) (fun h=>(orbitSum FS1 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*10)); exact R1
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Raw 105 (TwirlIndex 105 (Fin 3) (NonzeroScalar 13)) μ2 (fun h=>(orbitSum FD2 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*12)) (fun h=>(orbitSum FS2 h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*12)); exact R2
      · exact Fin.elim0 j
private theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 3,μ i=(([302032545048420968848360749741, 428969387280770160110831960415, 340384785516393914211637707414]:List ℤ)[i.val]!:ℝ)/1071386717845585043170830417570 := by
    intro i; fin_cases i
    · change μ0=(302032545048420968848360749741:ℝ)/1071386717845585043170830417570
      unfold μ0
      rw [show (∑ a,W0 a)=302032545048420968848360749741 by decide +kernel]
      norm_num
    · change μ1=(428969387280770160110831960415:ℝ)/1071386717845585043170830417570
      unfold μ1
      rw [show (∑ a,W1 a)=428969387280770160110831960415 by decide +kernel]
      norm_num
    · change μ2=(340384785516393914211637707414:ℝ)/1071386717845585043170830417570
      unfold μ2
      rw [show (∑ a,W2 a)=340384785516393914211637707414 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
private theorem scalePos : ∀ i,0<scale i := by decide
private theorem scaleC : ∀ i,c i*scale i=60 := by decide
private theorem ckdiff1_0 : 2*aggregate 1 FD0=196390994724386365111922603161272 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff1_1 : 2*aggregate 1 FD1=757511037923799657650566915266480 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff1_2 : 2*aggregate 1 FD2=453112971500573474514457168854576 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_1 : aggregate 1 (fun h=>20*total D c h)=aggregate 1 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 1 (target (N:=105) 1071386717845585043170830417570 60 1 20)=127023609267772562718333654307099200 by decide +kernel]
  linarith [ckdiff1_0,ckdiff1_1,ckdiff1_2]
private theorem ckdiff3_0 : 2*aggregate 3 FD0=117963639356083680748509895831428 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff3_1 : 2*aggregate 3 FD1=813433031410953680191287474614820 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff3_2 : 2*aggregate 3 FD2=946567195824833897272418496691512 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_3 : aggregate 3 (fun h=>20*total D c h)=aggregate 3 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 3 (target (N:=105) 1071386717845585043170830417570 60 1 20)=131523433482724019899651142060893200 by decide +kernel]
  linarith [ckdiff3_0,ckdiff3_1,ckdiff3_2]
private theorem ckdiff5_0 : 2*aggregate 5 FD0=124756302491444166556722454655052 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff5_1 : 2*aggregate 5 FD1=891236704370264841527736320196960 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff5_2 : 2*aggregate 5 FD2=830446106321303417544674480066376 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_5 : aggregate 5 (fun h=>20*total D c h)=aggregate 5 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 5 (target (N:=105) 1071386717845585043170830417570 60 1 20)=132423398325714311335914639611652000 by decide +kernel]
  linarith [ckdiff5_0,ckdiff5_1,ckdiff5_2]
private theorem ckdiff7_0 : 2*aggregate 7 FD0=177907916958626234926234380722316 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff7_1 : 2*aggregate 7 FD1=804279580287725189739486713955780 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff7_2 : 2*aggregate 7 FD2=623598952785746801784332430158712 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_7 : aggregate 7 (fun h=>20*total D c h)=aggregate 7 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 7 (target (N:=105) 1071386717845585043170830417570 60 1 20)=132809097544138721951456138561977200 by decide +kernel]
  linarith [ckdiff7_0,ckdiff7_1,ckdiff7_2]
private theorem ckdiff15_0 : 2*aggregate 15 FD0=118633778534614724444496893497752 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff15_1 : 2*aggregate 15 FD1=846178653093701049030650474475600 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff15_2 : 2*aggregate 15 FD2=939250208453962449939800812890984 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_15 : aggregate 15 (fun h=>20*total D c h)=aggregate 15 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 15 (target (N:=105) 1071386717845585043170830417570 60 1 20)=133323363168704602772178137162410800 by decide +kernel]
  linarith [ckdiff15_0,ckdiff15_1,ckdiff15_2]
private theorem ckdiff21_0 : 2*aggregate 21 FD0=124472619348027732817785299922372 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff21_1 : 2*aggregate 21 FD1=905648427857598829698952135463700 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff21_2 : 2*aggregate 21 FD2=835424761979636467001718374159712 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_21 : aggregate 21 (fun h=>20*total D c h)=aggregate 21 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 21 (target (N:=105) 1071386717845585043170830417570 60 1 20)=133451929574846072977358636812519200 by decide +kernel]
  linarith [ckdiff21_0,ckdiff21_1,ckdiff21_2]
private theorem ckdiff35_0 : 2*aggregate 35 FD0=141841522197423546750591972687912 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 35 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff35_1 : 2*aggregate 35 FD1=851404102078736245577223867907440 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 35 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff35_2 : 2*aggregate 35 FD2=798875863940726088454562251636152 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 35 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_35 : aggregate 35 (fun h=>20*total D c h)=aggregate 35 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 35 (target (N:=105) 1071386717845585043170830417570 60 1 20)=133580495980987543182539136462627600 by decide +kernel]
  linarith [ckdiff35_0,ckdiff35_1,ckdiff35_2]
private theorem ckdiff105_0 : 2*aggregate 105 FD0=125645538740143123040918071892256 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 105 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff105_1 : 2*aggregate 105 FD1=892256325544001933030530477663200 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 105 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff105_2 : 2*aggregate 105 FD2=849600424648919209872247717705344 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 105 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_105 : aggregate 105 (fun h=>20*total D c h)=aggregate 105 (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 105 (target (N:=105) 1071386717845585043170830417570 60 1 20)=133709062387129013387719636112736000 by decide +kernel]
  linarith [ckdiff105_0,ckdiff105_1,ckdiff105_2]
private theorem diffCert (v:ℕ) (hv:v∈(105:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=105) 1071386717845585043170830417570 60 1 20) := by
  rw [show (105:ℕ).divisors={1,3,5,7,15,21,35,105} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff_1
  · exact diff_3
  · exact diff_5
  · exact diff_7
  · exact diff_15
  · exact diff_21
  · exact diff_35
  · exact diff_105
private theorem cksum1_0 : 2*aggregate 1 FS0=-10066534350658236431958176037696 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum1_1 : 2*aggregate 1 FS1=188765207689567418289005387953620 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum1_2 : 2*aggregate 1 FS2=-166119043123531483355057409318168 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_1 : aggregate 1 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum1_0,cksum1_1,cksum1_2]
private theorem cksum3_0 : 2*aggregate 3 FS0=-32322681821639594145712227897192 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum3_1 : 2*aggregate 3 FS1=183481628486307993057764538910920 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum3_2 : 2*aggregate 3 FS2=-26241863253732026795044079309952 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_3 : aggregate 3 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum3_0,cksum3_1,cksum3_2]
private theorem cksum5_0 : 2*aggregate 5 FS0=-35661490023851973305023982918364 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum5_1 : 2*aggregate 5 FS1=142900909262304584430724086805260 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum5_2 : 2*aggregate 5 FS2=42487849028346338513274993343872 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_5 : aggregate 5 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum5_0,cksum5_1,cksum5_2]
private theorem cksum7_0 : 2*aggregate 7 FS0=16575179448062438920835364398724 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum7_1 : 2*aggregate 7 FS1=-148803891393341204952583521947220 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum7_2 : 2*aggregate 7 FS2=79113592983634812418088039944320 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_7 : aggregate 7 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum7_0,cksum7_1,cksum7_2]
private theorem cksum15_0 : 2*aggregate 15 FS0=-11911461838544013567296182583304 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum15_1 : 2*aggregate 15 FS1=43594183884185503531028922793080 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum15_2 : 2*aggregate 15 FS2=19155750370241477166542388148128 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_15 : aggregate 15 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum15_0,cksum15_1,cksum15_2]
private theorem cksum21_0 : 2*aggregate 21 FS0=-13872488959130122764687572058588 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum21_1 : 2*aggregate 21 FS1=55569837710944720431888393765420 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum21_2 : 2*aggregate 21 FS2=16551128501647072069859359833024 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_21 : aggregate 21 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum21_0,cksum21_1,cksum21_2]
private theorem cksum35_0 : 2*aggregate 35 FS0=3048798285999983765954985797232 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 35 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum35_1 : 2*aggregate 35 FS1=3912045348766695304561289263800 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 35 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum35_2 : 2*aggregate 35 FS2=-22987244134519936961203461899952 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 35 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_35 : aggregate 35 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum35_0,cksum35_1,cksum35_2]
private theorem cksum105_0 : 2*aggregate 105 FS0=1016266095333327921984995265744 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 105 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum105_1 : 2*aggregate 105 FS1=1304015116255565101520429754600 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 105 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum105_2 : 2*aggregate 105 FS2=-7662414711506645653734487299984 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 105 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_105 : aggregate 105 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum105_0,cksum105_1,cksum105_2]
private theorem sumCert (v:ℕ) (hv:v∈(105:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (105:ℕ).divisors={1,3,5,7,15,21,35,105} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum_1
  · exact sum_3
  · exact sum_5
  · exact sum_7
  · exact sum_15
  · exact sum_21
  · exact sum_35
  · exact sum_105
def law : WheelPuncturedLaw.Law 105 (Sigma J) (1/20) := by
  have R' : Raw 105 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((1071386717845585043170830417570:ℂ)*Fintype.card (UnitIndex 105)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 1071386717845585043170830417570 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 1071386717845585043170830417570 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed105
