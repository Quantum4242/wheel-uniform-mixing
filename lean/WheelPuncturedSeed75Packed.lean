import WheelPuncturedBuckets
import WheelPuncturedSixthRaw
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed75
open scoped BigOperators
open Finset CyclePilotPackedOdd CyclePilotCorePacked WheelPuncturedBuckets CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def data0 : Fin 7→ℕ := ![0xda5929335594460508ca43a84852,0x2930156a29c4c57628d54420512c0,0x1845b75291c559569891824841a20,0x2d6a16d04c35201496152190d8480,0x26d04e47256542eb21b8856e821c,0x2ba5428b42555434949536370388c,0x1b64102b4db5690c46c300842a880]
def t0 (a:Fin 7) (j:ZMod 75) : ZMod 6 := label 3 (data0 a) j
def W0 (a:Fin 7) : ℤ := ([45203165909275630256, 34198234586087029172, 168603395305740042219, 3429950086707884454, 59953640408940451602, 206829871948314199156, 44356774047907153690]:List ℤ)[a.val]!
private theorem sym0 (a:Fin 7) (j:ZMod 75) : t0 a (-j)=t0 a j := by simp [t0,label,distance_reflect]
private theorem nonneg0 : ∀ a:Fin 7,0≤W0 a := by decide +kernel
private theorem fibre0_3 (a:Fin 7) (j:ZMod 75) :
    ∑ l:Fin 3,t0 a (j+(l:ℕ) • (25:ZMod 75))=0 := by
  apply fibre_from_raw (N:=75) (Q:=6) 3 (data0 a) 3
  have h : ∀ a:Fin 7,∀ j:Fin 75,rawFibre 75 6 3 (data0 a) 3 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibre0_5 (a:Fin 7) (j:ZMod 75) :
    ∑ l:Fin 5,t0 a (j+(l:ℕ) • (15:ZMod 75))=0 := by
  apply fibre_from_raw (N:=75) (Q:=6) 3 (data0 a) 5
  have h : ∀ a:Fin 7,∀ j:Fin 75,rawFibre 75 6 3 (data0 a) 5 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibres0 (a:Fin 7) (p:ℕ) (hp:p.Prime) (hd:p∣75) (j:ZMod 75) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((75/p:ℕ):ZMod 75))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<75) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre0_3 a j
  · exact fibre0_5 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/2127206502485419696770
def R0 : Raw 75 (TwirlIndex 75 (Fin 7) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 2127206502485419696770 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
instance : Nonempty (NonzeroScalar 11) := ⟨⟨1,by decide⟩⟩
def data1 : Fin 2→ℕ := ![0xa2771197316585384628041575430a20942216,0x790646026811926729a0a8705a248851037484]
def t1 (a:Fin 2) (j:ZMod 75) : ZMod 11 := label 4 (data1 a) j
def W1 (a:Fin 2) : ℤ := ([660249930712117578885, 345734429802939972600]:List ℤ)[a.val]!
private theorem sym1 (a:Fin 2) (j:ZMod 75) : t1 a (-j)=t1 a j := by simp [t1,label,distance_reflect]
private theorem nonneg1 : ∀ a:Fin 2,0≤W1 a := by decide +kernel
private theorem fibre1_3 (a:Fin 2) (j:ZMod 75) :
    ∑ l:Fin 3,t1 a (j+(l:ℕ) • (25:ZMod 75))=0 := by
  apply fibre_from_raw (N:=75) (Q:=11) 4 (data1 a) 3
  have h : ∀ a:Fin 2,∀ j:Fin 75,rawFibre 75 11 4 (data1 a) 3 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibre1_5 (a:Fin 2) (j:ZMod 75) :
    ∑ l:Fin 5,t1 a (j+(l:ℕ) • (15:ZMod 75))=0 := by
  apply fibre_from_raw (N:=75) (Q:=11) 4 (data1 a) 5
  have h : ∀ a:Fin 2,∀ j:Fin 75,rawFibre 75 11 4 (data1 a) 5 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibres1 (a:Fin 2) (p:ℕ) (hp:p.Prime) (hd:p∣75) (j:ZMod 75) :
    ∑ l:Fin p,t1 a (j+(l:ℕ) • ((75/p:ℕ):ZMod 75))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<75) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre1_3 a j
  · exact fibre1_5 a j
def FD1 := weightedPunct (scalarKernel id) t1 W1
def FS1 := weightedPunct (scalarKernel Neg.neg) t1 W1
def μ1 : ℝ := ((∑ a,W1 a:ℤ):ℝ)/2127206502485419696770
def R1 : Raw 75 (TwirlIndex 75 (Fin 2) (NonzeroScalar 11)) μ1
    (fun h=>(orbitSum FD1 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*10))
    (fun h=>(orbitSum FS1 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*10)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t1 W1 2127206502485419696770 10 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym1 fibres1 nonneg1
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
instance : Nonempty (NonzeroScalar 13) := ⟨⟨1,by decide⟩⟩
def data2 : Fin 3→ℕ := ![0x553007233582c61c47871b492712697a4b6a,0x2b7a580863c3c3904c01a8450ba28b4063a572,0x596c584241840b7a11627cb8c9992133a82bb0]
def t2 (a:Fin 3) (j:ZMod 75) : ZMod 13 := label 4 (data2 a) j
def W2 (a:Fin 3) : ℤ := ([71234131138858021158, 431142302255943342834, 56270676282588390744]:List ℤ)[a.val]!
private theorem sym2 (a:Fin 3) (j:ZMod 75) : t2 a (-j)=t2 a j := by simp [t2,label,distance_reflect]
private theorem nonneg2 : ∀ a:Fin 3,0≤W2 a := by decide +kernel
private theorem fibre2_3 (a:Fin 3) (j:ZMod 75) :
    ∑ l:Fin 3,t2 a (j+(l:ℕ) • (25:ZMod 75))=0 := by
  apply fibre_from_raw (N:=75) (Q:=13) 4 (data2 a) 3
  have h : ∀ a:Fin 3,∀ j:Fin 75,rawFibre 75 13 4 (data2 a) 3 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibre2_5 (a:Fin 3) (j:ZMod 75) :
    ∑ l:Fin 5,t2 a (j+(l:ℕ) • (15:ZMod 75))=0 := by
  apply fibre_from_raw (N:=75) (Q:=13) 4 (data2 a) 5
  have h : ∀ a:Fin 3,∀ j:Fin 75,rawFibre 75 13 4 (data2 a) 5 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibres2 (a:Fin 3) (p:ℕ) (hp:p.Prime) (hd:p∣75) (j:ZMod 75) :
    ∑ l:Fin p,t2 a (j+(l:ℕ) • ((75/p:ℕ):ZMod 75))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<75) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre2_3 a j
  · exact fibre2_5 a j
def FD2 := weightedPunct (scalarKernel id) t2 W2
def FS2 := weightedPunct (scalarKernel Neg.neg) t2 W2
def μ2 : ℝ := ((∑ a,W2 a:ℤ):ℝ)/2127206502485419696770
def R2 : Raw 75 (TwirlIndex 75 (Fin 3) (NonzeroScalar 13)) μ2
    (fun h=>(orbitSum FD2 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*12))
    (fun h=>(orbitSum FS2 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*12)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t2 W2 2127206502485419696770 12 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym2 fibres2 nonneg2
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
def J (i:Fin 3) : Type :=
  match i.val with
  | 0 => TwirlIndex 75 (Fin 7) (Fin 2)
  | 1 => TwirlIndex 75 (Fin 2) (NonzeroScalar 11)
  | _ => TwirlIndex 75 (Fin 3) (NonzeroScalar 13)
instance (i:Fin 3) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 75 (Fin 7) (Fin 2)); infer_instance
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Fintype (TwirlIndex 75 (Fin 2) (NonzeroScalar 11)); infer_instance
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fintype (TwirlIndex 75 (Fin 3) (NonzeroScalar 13)); infer_instance
      · exact Fin.elim0 j
def μ (i:Fin 3) : ℝ :=
  match i.val with
  | 0 => μ0
  | 1 => μ1
  | _ => μ2
def D (i:Fin 3) : ZMod 75→ℤ :=
  match i.val with
  | 0 => FD0
  | 1 => FD1
  | _ => FD2
def S (i:Fin 3) : ZMod 75→ℤ :=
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
def R (i:Fin 3) : Raw 75 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 75 (TwirlIndex 75 (Fin 7) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*2)); exact R0
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Raw 75 (TwirlIndex 75 (Fin 2) (NonzeroScalar 11)) μ1 (fun h=>(orbitSum FD1 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*10)) (fun h=>(orbitSum FS1 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*10)); exact R1
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Raw 75 (TwirlIndex 75 (Fin 3) (NonzeroScalar 13)) μ2 (fun h=>(orbitSum FD2 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*12)) (fun h=>(orbitSum FS2 h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*12)); exact R2
      · exact Fin.elim0 j
private theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 3,μ i=(([562575032292972390549, 1005984360515057551485, 558647109677389754736]:List ℤ)[i.val]!:ℝ)/2127206502485419696770 := by
    intro i; fin_cases i
    · change μ0=(562575032292972390549:ℝ)/2127206502485419696770
      unfold μ0
      rw [show (∑ a,W0 a)=562575032292972390549 by decide +kernel]
      norm_num
    · change μ1=(1005984360515057551485:ℝ)/2127206502485419696770
      unfold μ1
      rw [show (∑ a,W1 a)=1005984360515057551485 by decide +kernel]
      norm_num
    · change μ2=(558647109677389754736:ℝ)/2127206502485419696770
      unfold μ2
      rw [show (∑ a,W2 a)=558647109677389754736 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
private theorem scalePos : ∀ i,0<scale i := by decide
private theorem scaleC : ∀ i,c i*scale i=60 := by decide
private theorem ckdiff1_0 : 2*aggregate 1 FD0=215632292594134130064636 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff1_1 : 2*aggregate 1 FD1=1126309246934366877722340 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff1_2 : 2*aggregate 1 FD2=943657959107355078735720 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_1 : aggregate 1 (fun h=>20*total D c h)=aggregate 1 (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 1 (target (N:=75) 2127206502485419696770 60 1 20)=179451140549670005619517200 by decide +kernel]
  linarith [ckdiff1_0,ckdiff1_1,ckdiff1_2]
private theorem ckdiff3_0 : 2*aggregate 3 FD0=264126265128325137655260 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff3_1 : 2*aggregate 3 FD1=1063790078747142720633660 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff3_2 : 2*aggregate 3 FD2=855349515876003203504592 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_3 : aggregate 3 (fun h=>20*total D c h)=aggregate 3 (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 3 (target (N:=75) 2127206502485419696770 60 1 20)=185832760057126264709827200 by decide +kernel]
  linarith [ckdiff3_0,ckdiff3_1,ckdiff3_2]
private theorem ckdiff5_0 : 2*aggregate 5 FD0=151063581533860515220272 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff5_1 : 2*aggregate 5 FD1=1617622851708212542787880 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff5_2 : 2*aggregate 5 FD2=894652767919332187890696 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_5 : aggregate 5 (fun h=>20*total D c h)=aggregate 5 (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 5 (target (N:=75) 2127206502485419696770 60 1 20)=187109083958617516527889200 by decide +kernel]
  linarith [ckdiff5_0,ckdiff5_1,ckdiff5_2]
private theorem ckdiff15_0 : 2*aggregate 15 FD0=198125407380613641219720 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff15_1 : 2*aggregate 15 FD1=1396796490409313863549680 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff15_2 : 2*aggregate 15 FD2=902799924427316883341088 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_15 : aggregate 15 (fun h=>20*total D c h)=aggregate 15 (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 15 (target (N:=75) 2127206502485419696770 60 1 20)=188385407860108768345951200 by decide +kernel]
  linarith [ckdiff15_0,ckdiff15_1,ckdiff15_2]
private theorem ckdiff25_0 : 2*aggregate 25 FD0=161666459534702726748144 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 25 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff25_1 : 2*aggregate 25 FD1=1412402042163140802284940 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 25 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff25_2 : 2*aggregate 25 FD2=1107932245004155050960480 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 25 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_25 : aggregate 25 (fun h=>20*total D c h)=aggregate 25 (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 25 (target (N:=75) 2127206502485419696770 60 1 20)=188640672640407018709563600 by decide +kernel]
  linarith [ckdiff25_0,ckdiff25_1,ckdiff25_2]
private theorem ckdiff75_0 : 2*aggregate 75 FD0=166522209558719827602504 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 75 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff75_1 : 2*aggregate 75 FD1=1488856853562285176197800 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 75 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff75_2 : 2*aggregate 75 FD2=992157266787044204411136 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 75 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_75 : aggregate 75 (fun h=>20*total D c h)=aggregate 75 (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 75 (target (N:=75) 2127206502485419696770 60 1 20)=188895937420705269073176000 by decide +kernel]
  linarith [ckdiff75_0,ckdiff75_1,ckdiff75_2]
private theorem diffCert (v:ℕ) (hv:v∈(75:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=75) 2127206502485419696770 60 1 20) := by
  rw [show (75:ℕ).divisors={1,3,5,15,25,75} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff_1
  · exact diff_3
  · exact diff_5
  · exact diff_15
  · exact diff_25
  · exact diff_75
private theorem cksum1_0 : 2*aggregate 1 FS0=86449171985095997012364 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum1_1 : 2*aggregate 1 FS1=-747962166208788836216340 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum1_2 : 2*aggregate 1 FS2=378859567539970621385424 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_1 : aggregate 1 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum1_0,cksum1_1,cksum1_2]
private theorem cksum3_0 : 2*aggregate 3 FS0=-14995770457772669738316 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum3_1 : 2*aggregate 3 FS1=-30327668650742315441160 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum3_2 : 2*aggregate 3 FS2=126367825127526796959288 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_3 : aggregate 3 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum3_0,cksum3_1,cksum3_2]
private theorem cksum5_0 : 2*aggregate 5 FS0=-8779356663286659571836 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum5_1 : 2*aggregate 5 FS1=-96283615093696318499640 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum5_2 : 2*aggregate 5 FS2=168216478092155539630584 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_5 : aggregate 5 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum5_0,cksum5_1,cksum5_2]
private theorem cksum15_0 : 2*aggregate 15 FS0=-65470576400778673751484 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum15_1 : 2*aggregate 15 FS1=56432085360759625030800 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum15_2 : 2*aggregate 15 FS2=325104955971760492471944 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_15 : aggregate 15 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum15_0,cksum15_1,cksum15_2]
private theorem cksum25_0 : 2*aggregate 25 FS0=-32177328431585003136756 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 25 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum25_1 : 2*aggregate 25 FS1=42986640163253390295120 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 25 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum25_2 : 2*aggregate 25 FS2=141480002393605950466392 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 25 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_25 : aggregate 25 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum25_0,cksum25_1,cksum25_2]
private theorem cksum75_0 : 2*aggregate 75 FS0=-10725776143861667712252 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 75 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum75_1 : 2*aggregate 75 FS1=14328880054417796765040 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 75 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum75_2 : 2*aggregate 75 FS2=47160000797868650155464 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 75 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_75 : aggregate 75 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum75_0,cksum75_1,cksum75_2]
private theorem sumCert (v:ℕ) (hv:v∈(75:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (75:ℕ).divisors={1,3,5,15,25,75} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum_1
  · exact sum_3
  · exact sum_5
  · exact sum_15
  · exact sum_25
  · exact sum_75
def law : WheelPuncturedLaw.Law 75 (Sigma J) (1/20) := by
  have R' : Raw 75 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((2127206502485419696770:ℂ)*Fintype.card (UnitIndex 75)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 2127206502485419696770 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 2127206502485419696770 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed75
