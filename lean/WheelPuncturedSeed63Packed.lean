import WheelPuncturedBuckets
import WheelPuncturedSixthRaw
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed63
open scoped BigOperators
open Finset CyclePilotPackedOdd CyclePilotCorePacked WheelPuncturedBuckets CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def data0 : Fin 7→ℕ := ![0x2020a380032220c315954a40,0x65391c6d98e0013952695b50,0x4ca6e060b44500811c8e2a5c,0xb722ad811c444015465058,0x91410d120a8ca48753264a54,0x249159894049a8c84c642882,0x7428200553008a1442502542]
def t0 (a:Fin 7) (j:ZMod 63) : ZMod 6 := label 3 (data0 a) j
def W0 (a:Fin 7) : ℤ := ([233726906147371921141, 285760530466286417685, 899590219358848583280, 380792869729563903040, 1003588715779336761646, 250775163519022285572, 208018938699989470196]:List ℤ)[a.val]!
private theorem sym0 (a:Fin 7) (j:ZMod 63) : t0 a (-j)=t0 a j := by simp [t0,label,distance_reflect]
private theorem nonneg0 : ∀ a:Fin 7,0≤W0 a := by decide +kernel
private theorem fibre0_3 (a:Fin 7) (j:ZMod 63) :
    ∑ l:Fin 3,t0 a (j+(l:ℕ) • (21:ZMod 63))=0 := by
  apply fibre_from_raw (N:=63) (Q:=6) 3 (data0 a) 3
  have h : ∀ a:Fin 7,∀ j:Fin 63,rawFibre 63 6 3 (data0 a) 3 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibre0_7 (a:Fin 7) (j:ZMod 63) :
    ∑ l:Fin 7,t0 a (j+(l:ℕ) • (9:ZMod 63))=0 := by
  apply fibre_from_raw (N:=63) (Q:=6) 3 (data0 a) 7
  have h : ∀ a:Fin 7,∀ j:Fin 63,rawFibre 63 6 3 (data0 a) 7 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibres0 (a:Fin 7) (p:ℕ) (hp:p.Prime) (hd:p∣63) (j:ZMod 63) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((63/p:ℕ):ZMod 63))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<63) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre0_3 a j
  · exact fibre0_7 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/9248687479973249872850
def R0 : Raw 63 (TwirlIndex 63 (Fin 7) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 9248687479973249872850 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
instance : Nonempty (NonzeroScalar 11) := ⟨⟨1,by decide⟩⟩
def data1 : Fin 2→ℕ := ![0x7428827927515037a03a968634212431,0x46661a875888125339a12420394671]
def t1 (a:Fin 2) (j:ZMod 63) : ZMod 11 := label 4 (data1 a) j
def W1 (a:Fin 2) : ℤ := ([1928511769797408478800, 977748530189113147920]:List ℤ)[a.val]!
private theorem sym1 (a:Fin 2) (j:ZMod 63) : t1 a (-j)=t1 a j := by simp [t1,label,distance_reflect]
private theorem nonneg1 : ∀ a:Fin 2,0≤W1 a := by decide +kernel
private theorem fibre1_3 (a:Fin 2) (j:ZMod 63) :
    ∑ l:Fin 3,t1 a (j+(l:ℕ) • (21:ZMod 63))=0 := by
  apply fibre_from_raw (N:=63) (Q:=11) 4 (data1 a) 3
  have h : ∀ a:Fin 2,∀ j:Fin 63,rawFibre 63 11 4 (data1 a) 3 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibre1_7 (a:Fin 2) (j:ZMod 63) :
    ∑ l:Fin 7,t1 a (j+(l:ℕ) • (9:ZMod 63))=0 := by
  apply fibre_from_raw (N:=63) (Q:=11) 4 (data1 a) 7
  have h : ∀ a:Fin 2,∀ j:Fin 63,rawFibre 63 11 4 (data1 a) 7 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibres1 (a:Fin 2) (p:ℕ) (hp:p.Prime) (hd:p∣63) (j:ZMod 63) :
    ∑ l:Fin p,t1 a (j+(l:ℕ) • ((63/p:ℕ):ZMod 63))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<63) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre1_3 a j
  · exact fibre1_7 a j
def FD1 := weightedPunct (scalarKernel id) t1 W1
def FS1 := weightedPunct (scalarKernel Neg.neg) t1 W1
def μ1 : ℝ := ((∑ a,W1 a:ℤ):ℝ)/9248687479973249872850
def R1 : Raw 63 (TwirlIndex 63 (Fin 2) (NonzeroScalar 11)) μ1
    (fun h=>(orbitSum FD1 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*10))
    (fun h=>(orbitSum FS1 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*10)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t1 W1 9248687479973249872850 10 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym1 fibres1 nonneg1
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
instance : Nonempty (NonzeroScalar 13) := ⟨⟨1,by decide⟩⟩
def data2 : Fin 3→ℕ := ![0x1c150438376a3aabac55b19793b08791,0xa061834a570a907741b82159b1323c90,0x18b8338c2756ac969b520c3a71492103]
def t2 (a:Fin 3) (j:ZMod 63) : ZMod 13 := label 4 (data2 a) j
def W2 (a:Fin 3) : ℤ := ([501147185348938079556, 2254570618885804770672, 324456032051566053342]:List ℤ)[a.val]!
private theorem sym2 (a:Fin 3) (j:ZMod 63) : t2 a (-j)=t2 a j := by simp [t2,label,distance_reflect]
private theorem nonneg2 : ∀ a:Fin 3,0≤W2 a := by decide +kernel
private theorem fibre2_3 (a:Fin 3) (j:ZMod 63) :
    ∑ l:Fin 3,t2 a (j+(l:ℕ) • (21:ZMod 63))=0 := by
  apply fibre_from_raw (N:=63) (Q:=13) 4 (data2 a) 3
  have h : ∀ a:Fin 3,∀ j:Fin 63,rawFibre 63 13 4 (data2 a) 3 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibre2_7 (a:Fin 3) (j:ZMod 63) :
    ∑ l:Fin 7,t2 a (j+(l:ℕ) • (9:ZMod 63))=0 := by
  apply fibre_from_raw (N:=63) (Q:=13) 4 (data2 a) 7
  have h : ∀ a:Fin 3,∀ j:Fin 63,rawFibre 63 13 4 (data2 a) 7 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibres2 (a:Fin 3) (p:ℕ) (hp:p.Prime) (hd:p∣63) (j:ZMod 63) :
    ∑ l:Fin p,t2 a (j+(l:ℕ) • ((63/p:ℕ):ZMod 63))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<63) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre2_3 a j
  · exact fibre2_7 a j
def FD2 := weightedPunct (scalarKernel id) t2 W2
def FS2 := weightedPunct (scalarKernel Neg.neg) t2 W2
def μ2 : ℝ := ((∑ a,W2 a:ℤ):ℝ)/9248687479973249872850
def R2 : Raw 63 (TwirlIndex 63 (Fin 3) (NonzeroScalar 13)) μ2
    (fun h=>(orbitSum FD2 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*12))
    (fun h=>(orbitSum FS2 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*12)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t2 W2 9248687479973249872850 12 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym2 fibres2 nonneg2
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
def J (i:Fin 3) : Type :=
  match i.val with
  | 0 => TwirlIndex 63 (Fin 7) (Fin 2)
  | 1 => TwirlIndex 63 (Fin 2) (NonzeroScalar 11)
  | _ => TwirlIndex 63 (Fin 3) (NonzeroScalar 13)
instance (i:Fin 3) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 63 (Fin 7) (Fin 2)); infer_instance
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Fintype (TwirlIndex 63 (Fin 2) (NonzeroScalar 11)); infer_instance
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fintype (TwirlIndex 63 (Fin 3) (NonzeroScalar 13)); infer_instance
      · exact Fin.elim0 j
def μ (i:Fin 3) : ℝ :=
  match i.val with
  | 0 => μ0
  | 1 => μ1
  | _ => μ2
def D (i:Fin 3) : ZMod 63→ℤ :=
  match i.val with
  | 0 => FD0
  | 1 => FD1
  | _ => FD2
def S (i:Fin 3) : ZMod 63→ℤ :=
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
def R (i:Fin 3) : Raw 63 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 63 (TwirlIndex 63 (Fin 7) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*2)); exact R0
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Raw 63 (TwirlIndex 63 (Fin 2) (NonzeroScalar 11)) μ1 (fun h=>(orbitSum FD1 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*10)) (fun h=>(orbitSum FS1 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*10)); exact R1
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Raw 63 (TwirlIndex 63 (Fin 3) (NonzeroScalar 13)) μ2 (fun h=>(orbitSum FD2 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*12)) (fun h=>(orbitSum FS2 h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*12)); exact R2
      · exact Fin.elim0 j
private theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 3,μ i=(([3262253343700419342560, 2906260299986521626720, 3080173836286308903570]:List ℤ)[i.val]!:ℝ)/9248687479973249872850 := by
    intro i; fin_cases i
    · change μ0=(3262253343700419342560:ℝ)/9248687479973249872850
      unfold μ0
      rw [show (∑ a,W0 a)=3262253343700419342560 by decide +kernel]
      norm_num
    · change μ1=(2906260299986521626720:ℝ)/9248687479973249872850
      unfold μ1
      rw [show (∑ a,W1 a)=2906260299986521626720 by decide +kernel]
      norm_num
    · change μ2=(3080173836286308903570:ℝ)/9248687479973249872850
      unfold μ2
      rw [show (∑ a,W2 a)=3080173836286308903570 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
private theorem scalePos : ∀ i,0<scale i := by decide
private theorem scaleC : ∀ i,c i*scale i=60 := by decide
private theorem ckdiff1_0 : 2*aggregate 1 FD0=1151321390544616733674804 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff1_1 : 2*aggregate 1 FD1=2398154887775152603606080 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff1_2 : 2*aggregate 1 FD2=3288230413092302493884640 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_1 : aggregate 1 (fun h=>20*total D c h)=aggregate 1 (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 1 (target (N:=63) 9248687479973249872850 60 1 20)=653697231084509301013038000 by decide +kernel]
  linarith [ckdiff1_0,ckdiff1_1,ckdiff1_2]
private theorem ckdiff3_0 : 2*aggregate 3 FD0=625856724470851197803336 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff3_1 : 2*aggregate 3 FD1=3722222231783450481440640 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff3_2 : 2*aggregate 3 FD2=5318271445715590049303616 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_3 : aggregate 3 (fun h=>20*total D c h)=aggregate 3 (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 3 (target (N:=63) 9248687479973249872850 60 1 20)=677003923534041890692620000 by decide +kernel]
  linarith [ckdiff3_0,ckdiff3_1,ckdiff3_2]
private theorem ckdiff7_0 : 2*aggregate 7 FD0=890907174670439932765760 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff7_1 : 2*aggregate 7 FD1=3194594453299266405822720 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff7_2 : 2*aggregate 7 FD2=4494303178410693328439616 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_7 : aggregate 7 (fun h=>20*total D c h)=aggregate 7 (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 7 (target (N:=63) 9248687479973249872850 60 1 20)=683662978519622630601072000 by decide +kernel]
  linarith [ckdiff7_0,ckdiff7_1,ckdiff7_2]
private theorem ckdiff9_0 : 2*aggregate 9 FD0=746328181457035204722552 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 9 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff9_1 : 2*aggregate 9 FD1=4040847755324218752925440 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 9 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff9_2 : 2*aggregate 9 FD2=4368470025213114679870440 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 9 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_9 : aggregate 9 (fun h=>20*total D c h)=aggregate 9 (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 9 (target (N:=63) 9248687479973249872850 60 1 20)=684772821017219420585814000 by decide +kernel]
  linarith [ckdiff9_0,ckdiff9_1,ckdiff9_2]
private theorem ckdiff21_0 : 2*aggregate 21 FD0=778066408683070711957896 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff21_1 : 2*aggregate 21 FD1=3524762189154776179484160 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff21_2 : 2*aggregate 21 FD2=4841737041164104323977592 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_21 : aggregate 21 (fun h=>20*total D c h)=aggregate 21 (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 21 (target (N:=63) 9248687479973249872850 60 1 20)=686992506012413000555298000 by decide +kernel]
  linarith [ckdiff21_0,ckdiff21_1,ckdiff21_2]
private theorem ckdiff63_0 : 2*aggregate 63 FD0=809038829237703996954880 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 63 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff63_1 : 2*aggregate 63 FD1=3603762771983286817132800 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 63 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff63_2 : 2*aggregate 63 FD2=4583298668394027648512160 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 63 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_63 : aggregate 63 (fun h=>20*total D c h)=aggregate 63 (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 63 (target (N:=63) 9248687479973249872850 60 1 20)=688102348510009790540040000 by decide +kernel]
  linarith [ckdiff63_0,ckdiff63_1,ckdiff63_2]
private theorem diffCert (v:ℕ) (hv:v∈(63:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=63) 9248687479973249872850 60 1 20) := by
  rw [show (63:ℕ).divisors={1,3,7,9,21,63} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff_1
  · exact diff_3
  · exact diff_7
  · exact diff_9
  · exact diff_21
  · exact diff_63
private theorem cksum1_0 : 2*aggregate 1 FS0=250637848676255287563316 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum1_1 : 2*aggregate 1 FS1=-200000405970195438516480 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum1_2 : 2*aggregate 1 FS2=-1263826604893297199160120 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_1 : aggregate 1 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum1_0,cksum1_1,cksum1_2]
private theorem cksum3_0 : 2*aggregate 3 FS0=108112045404311023146500 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum3_1 : 2*aggregate 3 FS1=-1933070410892104559000640 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum3_2 : 2*aggregate 3 FS2=1671012220644659331921768 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_3 : aggregate 3 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum3_0,cksum3_1,cksum3_2]
private theorem cksum7_0 : 2*aggregate 7 FS0=11741297723564982892748 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 7 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum7_1 : 2*aggregate 7 FS1=386083894054537406956800 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 7 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum7_2 : 2*aggregate 7 FS2=-533748459206834785704648 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 7 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_7 : aggregate 7 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum7_0,cksum7_1,cksum7_2]
private theorem cksum9_0 : 2*aggregate 9 FS0=-36167383113347773703988 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 9 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum9_1 : 2*aggregate 9 FS1=-265084070912852606088960 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 9 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum9_2 : 2*aggregate 9 FS2=535105183775509769530680 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 9 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_9 : aggregate 9 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum9_0,cksum9_1,cksum9_2]
private theorem cksum21_0 : 2*aggregate 21 FS0=9145563554548445030292 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 21 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum21_1 : 2*aggregate 21 FS1=-184813306413581400160320 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 21 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum21_2 : 2*aggregate 21 FS2=166902586369007010010632 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 21 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_21 : aggregate 21 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum21_0,cksum21_1,cksum21_2]
private theorem cksum63_0 : 2*aggregate 63 FS0=3048521184849481676764 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 63 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum63_1 : 2*aggregate 63 FS1=-61604435471193800053440 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 63 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum63_2 : 2*aggregate 63 FS2=55634195456335670003544 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 63 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_63 : aggregate 63 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum63_0,cksum63_1,cksum63_2]
private theorem sumCert (v:ℕ) (hv:v∈(63:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (63:ℕ).divisors={1,3,7,9,21,63} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum_1
  · exact sum_3
  · exact sum_7
  · exact sum_9
  · exact sum_21
  · exact sum_63
def law : WheelPuncturedLaw.Law 63 (Sigma J) (1/20) := by
  have R' : Raw 63 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((9248687479973249872850:ℂ)*Fintype.card (UnitIndex 63)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 9248687479973249872850 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 9248687479973249872850 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed63
