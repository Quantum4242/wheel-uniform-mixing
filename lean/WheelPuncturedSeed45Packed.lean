import WheelPuncturedBuckets
import WheelPuncturedSixthRaw
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed45
open scoped BigOperators
open Finset CyclePilotPackedOdd CyclePilotCorePacked WheelPuncturedBuckets CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def data0 : Fin 5→ℕ := ![0xd0b18242a1d8420ec,0x155a5d724952a93358,0x10930b4518612612d2,0xc2a2ba298ea24ba9a,0x1b6cd10349b609158]
def t0 (a:Fin 5) (j:ZMod 45) : ZMod 6 := label 3 (data0 a) j
def W0 (a:Fin 5) : ℤ := ([208693329168374952, 368483350522706166, 124946601595075150, 30393982760515044, 108330963744091814]:List ℤ)[a.val]!
private theorem sym0 (a:Fin 5) (j:ZMod 45) : t0 a (-j)=t0 a j := by simp [t0,label,distance_reflect]
private theorem nonneg0 : ∀ a:Fin 5,0≤W0 a := by decide +kernel
private theorem fibre0_3 (a:Fin 5) (j:ZMod 45) :
    ∑ l:Fin 3,t0 a (j+(l:ℕ) • (15:ZMod 45))=0 := by
  apply fibre_from_raw (N:=45) (Q:=6) 3 (data0 a) 3
  have h : ∀ a:Fin 5,∀ j:Fin 45,rawFibre 45 6 3 (data0 a) 3 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibre0_5 (a:Fin 5) (j:ZMod 45) :
    ∑ l:Fin 5,t0 a (j+(l:ℕ) • (9:ZMod 45))=0 := by
  apply fibre_from_raw (N:=45) (Q:=6) 3 (data0 a) 5
  have h : ∀ a:Fin 5,∀ j:Fin 45,rawFibre 45 6 3 (data0 a) 5 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibres0 (a:Fin 5) (p:ℕ) (hp:p.Prime) (hd:p∣45) (j:ZMod 45) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((45/p:ℕ):ZMod 45))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<45) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre0_3 a j
  · exact fibre0_5 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/10973365983530095860
def R0 : Raw 45 (TwirlIndex 45 (Fin 5) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 10973365983530095860 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
instance : Nonempty (NonzeroScalar 11) := ⟨⟨1,by decide⟩⟩
def data1 : Fin 6→ℕ := ![0x704011a0940a6a13111a630,0x266a2861a3237a276997069,0x42aa5908214453076782196,0x21a1a920a3a961729612aa0,0xa6460527106937019475688,0x29932410684789364515a40]
def t1 (a:Fin 6) (j:ZMod 45) : ZMod 11 := label 4 (data1 a) j
def W1 (a:Fin 6) : ℤ := ([181285787117012655, 640079405563885125, 5146765229658446025, 336198205631995830, 1803503379902796105, 760576533505279860]:List ℤ)[a.val]!
private theorem sym1 (a:Fin 6) (j:ZMod 45) : t1 a (-j)=t1 a j := by simp [t1,label,distance_reflect]
private theorem nonneg1 : ∀ a:Fin 6,0≤W1 a := by decide +kernel
private theorem fibre1_3 (a:Fin 6) (j:ZMod 45) :
    ∑ l:Fin 3,t1 a (j+(l:ℕ) • (15:ZMod 45))=0 := by
  apply fibre_from_raw (N:=45) (Q:=11) 4 (data1 a) 3
  have h : ∀ a:Fin 6,∀ j:Fin 45,rawFibre 45 11 4 (data1 a) 3 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibre1_5 (a:Fin 6) (j:ZMod 45) :
    ∑ l:Fin 5,t1 a (j+(l:ℕ) • (9:ZMod 45))=0 := by
  apply fibre_from_raw (N:=45) (Q:=11) 4 (data1 a) 5
  have h : ∀ a:Fin 6,∀ j:Fin 45,rawFibre 45 11 4 (data1 a) 5 j.val%11=0 := by decide +kernel
  exact h a
private theorem fibres1 (a:Fin 6) (p:ℕ) (hp:p.Prime) (hd:p∣45) (j:ZMod 45) :
    ∑ l:Fin p,t1 a (j+(l:ℕ) • ((45/p:ℕ):ZMod 45))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<45) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre1_3 a j
  · exact fibre1_5 a j
def FD1 := weightedPunct (scalarKernel id) t1 W1
def FS1 := weightedPunct (scalarKernel Neg.neg) t1 W1
def μ1 : ℝ := ((∑ a,W1 a:ℤ):ℝ)/10973365983530095860
def R1 : Raw 45 (TwirlIndex 45 (Fin 6) (NonzeroScalar 11)) μ1
    (fun h=>(orbitSum FD1 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*10))
    (fun h=>(orbitSum FS1 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*10)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t1 W1 10973365983530095860 10 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym1 fibres1 nonneg1
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
instance : Nonempty (NonzeroScalar 13) := ⟨⟨1,by decide⟩⟩
def data2 : Fin 1→ℕ := ![0x453b1a07870326bb28cc95c]
def t2 (a:Fin 1) (j:ZMod 45) : ZMod 13 := label 4 (data2 a) j
def W2 (a:Fin 1) : ℤ := ([1264109214359917134]:List ℤ)[a.val]!
private theorem sym2 (a:Fin 1) (j:ZMod 45) : t2 a (-j)=t2 a j := by simp [t2,label,distance_reflect]
private theorem nonneg2 : ∀ a:Fin 1,0≤W2 a := by decide +kernel
private theorem fibre2_3 (a:Fin 1) (j:ZMod 45) :
    ∑ l:Fin 3,t2 a (j+(l:ℕ) • (15:ZMod 45))=0 := by
  apply fibre_from_raw (N:=45) (Q:=13) 4 (data2 a) 3
  have h : ∀ a:Fin 1,∀ j:Fin 45,rawFibre 45 13 4 (data2 a) 3 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibre2_5 (a:Fin 1) (j:ZMod 45) :
    ∑ l:Fin 5,t2 a (j+(l:ℕ) • (9:ZMod 45))=0 := by
  apply fibre_from_raw (N:=45) (Q:=13) 4 (data2 a) 5
  have h : ∀ a:Fin 1,∀ j:Fin 45,rawFibre 45 13 4 (data2 a) 5 j.val%13=0 := by decide +kernel
  exact h a
private theorem fibres2 (a:Fin 1) (p:ℕ) (hp:p.Prime) (hd:p∣45) (j:ZMod 45) :
    ∑ l:Fin p,t2 a (j+(l:ℕ) • ((45/p:ℕ):ZMod 45))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<45) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre2_3 a j
  · exact fibre2_5 a j
def FD2 := weightedPunct (scalarKernel id) t2 W2
def FS2 := weightedPunct (scalarKernel Neg.neg) t2 W2
def μ2 : ℝ := ((∑ a,W2 a:ℤ):ℝ)/10973365983530095860
def R2 : Raw 45 (TwirlIndex 45 (Fin 1) (NonzeroScalar 13)) μ2
    (fun h=>(orbitSum FD2 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*12))
    (fun h=>(orbitSum FS2 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*12)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t2 W2 10973365983530095860 12 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym2 fibres2 nonneg2
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
def J (i:Fin 3) : Type :=
  match i.val with
  | 0 => TwirlIndex 45 (Fin 5) (Fin 2)
  | 1 => TwirlIndex 45 (Fin 6) (NonzeroScalar 11)
  | _ => TwirlIndex 45 (Fin 1) (NonzeroScalar 13)
instance (i:Fin 3) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 45 (Fin 5) (Fin 2)); infer_instance
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Fintype (TwirlIndex 45 (Fin 6) (NonzeroScalar 11)); infer_instance
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fintype (TwirlIndex 45 (Fin 1) (NonzeroScalar 13)); infer_instance
      · exact Fin.elim0 j
def μ (i:Fin 3) : ℝ :=
  match i.val with
  | 0 => μ0
  | 1 => μ1
  | _ => μ2
def D (i:Fin 3) : ZMod 45→ℤ :=
  match i.val with
  | 0 => FD0
  | 1 => FD1
  | _ => FD2
def S (i:Fin 3) : ZMod 45→ℤ :=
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
def R (i:Fin 3) : Raw 45 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 45 (TwirlIndex 45 (Fin 5) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*2)); exact R0
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Raw 45 (TwirlIndex 45 (Fin 6) (NonzeroScalar 11)) μ1 (fun h=>(orbitSum FD1 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*10)) (fun h=>(orbitSum FS1 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*10)); exact R1
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Raw 45 (TwirlIndex 45 (Fin 1) (NonzeroScalar 13)) μ2 (fun h=>(orbitSum FD2 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*12)) (fun h=>(orbitSum FS2 h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*12)); exact R2
      · exact Fin.elim0 j
private theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 3,μ i=(([840848227790763126, 8868408541379415600, 1264109214359917134]:List ℤ)[i.val]!:ℝ)/10973365983530095860 := by
    intro i; fin_cases i
    · change μ0=(840848227790763126:ℝ)/10973365983530095860
      unfold μ0
      rw [show (∑ a,W0 a)=840848227790763126 by decide +kernel]
      norm_num
    · change μ1=(8868408541379415600:ℝ)/10973365983530095860
      unfold μ1
      rw [show (∑ a,W1 a)=8868408541379415600 by decide +kernel]
      norm_num
    · change μ2=(1264109214359917134:ℝ)/10973365983530095860
      unfold μ2
      rw [show (∑ a,W2 a)=1264109214359917134 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
private theorem scalePos : ∀ i,0<scale i := by decide
private theorem scaleC : ∀ i,c i*scale i=60 := by decide
private theorem ckdiff1_0 : 2*aggregate 1 FD0=356833640979599553000 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff1_1 : 2*aggregate 1 FD1=6850212492539597730120 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff1_2 : 2*aggregate 1 FD2=647223917752277572608 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_1 : aggregate 1 (fun h=>20*total D c h)=aggregate 1 (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 1 (target (N:=45) 10973365983530095860 60 1 20)=550424037733869608337600 by decide +kernel]
  linarith [ckdiff1_0,ckdiff1_1,ckdiff1_2]
private theorem ckdiff3_0 : 2*aggregate 3 FD0=366035461160960230992 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff3_1 : 2*aggregate 3 FD1=6872155133504314341600 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff3_2 : 2*aggregate 3 FD2=960723002913537021840 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_3 : aggregate 3 (fun h=>20*total D c h)=aggregate 3 (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 3 (target (N:=45) 10973365983530095860 60 1 20)=570176096504223780885600 by decide +kernel]
  linarith [ckdiff3_0,ckdiff3_1,ckdiff3_2]
private theorem ckdiff5_0 : 2*aggregate 5 FD0=154192107300310389024 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff5_1 : 2*aggregate 5 FD1=7988784703946344679040 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff5_2 : 2*aggregate 5 FD2=970835876628416358912 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_5 : aggregate 5 (fun h=>20*total D c h)=aggregate 5 (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 5 (target (N:=45) 10973365983530095860 60 1 20)=574126508258294615395200 by decide +kernel]
  linarith [ckdiff5_0,ckdiff5_1,ckdiff5_2]
private theorem ckdiff9_0 : 2*aggregate 9 FD0=276138349558423048752 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 9 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff9_1 : 2*aggregate 9 FD1=7052141587044326071200 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 9 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff9_2 : 2*aggregate 9 FD2=1415802320083107190080 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 9 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_9 : aggregate 9 (fun h=>20*total D c h)=aggregate 9 (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 9 (target (N:=45) 10973365983530095860 60 1 20)=576760116094341838401600 by decide +kernel]
  linarith [ckdiff9_0,ckdiff9_1,ckdiff9_2]
private theorem ckdiff15_0 : 2*aggregate 15 FD0=154417696755933770544 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff15_1 : 2*aggregate 15 FD1=7771179228029026853340 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff15_2 : 2*aggregate 15 FD2=1309617146076874150824 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_15 : aggregate 15 (fun h=>20*total D c h)=aggregate 15 (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 15 (target (N:=45) 10973365983530095860 60 1 20)=578076920012365449904800 by decide +kernel]
  linarith [ckdiff15_0,ckdiff15_1,ckdiff15_2]
private theorem ckdiff45_0 : 2*aggregate 45 FD0=147989288091174310176 := by
  unfold FD0 t0
  rw [←rawPunct6D_eq 45 (by decide) 3 data0 W0]
  decide +kernel
private theorem ckdiff45_1 : 2*aggregate 45 FD1=7804199516413885728000 := by
  unfold FD1 t1
  rw [←rawPunctQD_eq (Q:=11) 45 (by decide) 4 data1 W1]
  decide +kernel
private theorem ckdiff45_2 : 2*aggregate 45 FD2=1334899330364072493504 := by
  unfold FD2 t2
  rw [←rawPunctQD_eq (Q:=13) 45 (by decide) 4 data2 W2]
  decide +kernel
private theorem diff_45 : aggregate 45 (fun h=>20*total D c h)=aggregate 45 (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [aggregate_mul,aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,D,c]
  norm_num [Fin.val_succ]
  rw [show aggregate 45 (target (N:=45) 10973365983530095860 60 1 20)=579393723930389061408000 by decide +kernel]
  linarith [ckdiff45_0,ckdiff45_1,ckdiff45_2]
private theorem diffCert (v:ℕ) (hv:v∈(45:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=45) 10973365983530095860 60 1 20) := by
  rw [show (45:ℕ).divisors={1,3,5,9,15,45} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact diff_1
  · exact diff_3
  · exact diff_5
  · exact diff_9
  · exact diff_15
  · exact diff_45
private theorem cksum1_0 : 2*aggregate 1 FS0=-109929174160141806888 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 1 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum1_1 : 2*aggregate 1 FS1=503295199607512072860 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 1 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum1_2 : 2*aggregate 1 FS2=55620805431836353896 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 1 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_1 : aggregate 1 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum1_0,cksum1_1,cksum1_2]
private theorem cksum3_0 : 2*aggregate 3 FS0=-229445524627521152544 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 3 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum3_1 : 2*aggregate 3 FS1=1003961912176815154200 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 3 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum3_2 : 2*aggregate 3 FS2=171918853152948730224 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 3 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_3 : aggregate 3 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum3_0,cksum3_1,cksum3_2]
private theorem cksum5_0 : 2*aggregate 5 FS0=31922904087919940568 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 5 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum5_1 : 2*aggregate 5 FS1=17360769570788695920 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 5 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum5_2 : 2*aggregate 5 FS2=-212370348012466078512 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 5 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_5 : aggregate 5 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum5_0,cksum5_1,cksum5_2]
private theorem cksum9_0 : 2*aggregate 9 FS0=-96683808164262836352 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 9 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum9_1 : 2*aggregate 9 FS1=563479291064108933580 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 9 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum9_2 : 2*aggregate 9 FS2=-96072300291353702184 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 9 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_9 : aggregate 9 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum9_0,cksum9_1,cksum9_2]
private theorem cksum15_0 : 2*aggregate 15 FS0=-21444303083980776912 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 15 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum15_1 : 2*aggregate 15 FS1=56657146845507199200 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 15 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum15_2 : 2*aggregate 15 FS2=60677242289276022432 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 15 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_15 : aggregate 15 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum15_0,cksum15_1,cksum15_2]
private theorem cksum45_0 : 2*aggregate 45 FS0=-7148101027993592304 := by
  unfold FS0 t0
  rw [←rawPunct6S_eq 45 (by decide) 3 data0 W0]
  decide +kernel
private theorem cksum45_1 : 2*aggregate 45 FS1=18885715615169066400 := by
  unfold FS1 t1
  rw [←rawPunctQS_eq (Q:=11) 45 (by decide) 4 data1 W1]
  decide +kernel
private theorem cksum45_2 : 2*aggregate 45 FS2=20225747429758674144 := by
  unfold FS2 t2
  rw [←rawPunctQS_eq (Q:=13) 45 (by decide) 4 data2 W2]
  decide +kernel
private theorem sum_45 : aggregate 45 (total S c)=0 := by
  rw [aggregate_total]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,S,c]
  norm_num [Fin.val_succ]
  linarith [cksum45_0,cksum45_1,cksum45_2]
private theorem sumCert (v:ℕ) (hv:v∈(45:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (45:ℕ).divisors={1,3,5,9,15,45} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sum_1
  · exact sum_3
  · exact sum_5
  · exact sum_9
  · exact sum_15
  · exact sum_45
def law : WheelPuncturedLaw.Law 45 (Sigma J) (1/20) := by
  have R' : Raw 45 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((10973365983530095860:ℂ)*Fintype.card (UnitIndex 45)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 10973365983530095860 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 10973365983530095860 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed45
