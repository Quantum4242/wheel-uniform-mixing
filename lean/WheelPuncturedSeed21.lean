import WheelPuncturedAggregate
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed21
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def t0 (a:Fin 3) (j:ZMod 21) : ZMod 6 :=
  ((([[4, 1, 2, 2, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 1, 3, 2, 2, 2, 2, 1], [2, 4, 4, 1, 1, 1, 3, 5, 5, 1, 4, 4, 1, 5, 5, 3, 1, 1, 1, 4, 4], [0, 5, 2, 3, 3, 1, 3, 3, 4, 3, 0, 0, 3, 4, 3, 3, 1, 3, 3, 2, 5]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def W0 (a:Fin 3) : ℤ := ([6396957567, 11993141017, 5539644968]:List ℤ)[a.val]!
private theorem sym0 : ∀ a:Fin 3,∀ j:ZMod 21,t0 a (-j)=t0 a j := by decide +kernel
private theorem nonneg0 : ∀ a:Fin 3,0≤W0 a := by decide +kernel
private theorem fibre0_3 : ∀ a:Fin 3,∀ j:ZMod 21,∑ l:Fin 3,t0 a (j+(l:ℕ) • (7:ZMod 21))=0 := by decide +kernel
private theorem fibre0_7 : ∀ a:Fin 3,∀ j:ZMod 21,∑ l:Fin 7,t0 a (j+(l:ℕ) • (3:ZMod 21))=0 := by decide +kernel
private theorem fibres0 (a:Fin 3) (p:ℕ) (hp:p.Prime) (hd:p∣21) (j:ZMod 21) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((21/p:ℕ):ZMod 21))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<21) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre0_3 a j
  · exact fibre0_7 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/385539537240
def R0 : Raw 21 (TwirlIndex 21 (Fin 3) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 385539537240 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
instance : Nonempty (NonzeroScalar 11) := ⟨⟨1,by decide⟩⟩
def t1 (a:Fin 3) (j:ZMod 21) : ZMod 11 :=
  ((([[8, 3, 0, 4, 8, 10, 2, 7, 6, 1, 10, 10, 1, 6, 7, 2, 10, 8, 4, 0, 3], [0, 2, 4, 3, 10, 1, 2, 0, 7, 6, 9, 9, 6, 7, 0, 2, 1, 10, 3, 4, 2], [10, 9, 8, 10, 4, 2, 6, 6, 7, 1, 8, 8, 1, 7, 6, 6, 2, 4, 10, 8, 9]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def W1 (a:Fin 3) : ℤ := ([47391286540, 56232454460, 26121697680]:List ℤ)[a.val]!
private theorem sym1 : ∀ a:Fin 3,∀ j:ZMod 21,t1 a (-j)=t1 a j := by decide +kernel
private theorem nonneg1 : ∀ a:Fin 3,0≤W1 a := by decide +kernel
private theorem fibre1_3 : ∀ a:Fin 3,∀ j:ZMod 21,∑ l:Fin 3,t1 a (j+(l:ℕ) • (7:ZMod 21))=0 := by decide +kernel
private theorem fibre1_7 : ∀ a:Fin 3,∀ j:ZMod 21,∑ l:Fin 7,t1 a (j+(l:ℕ) • (3:ZMod 21))=0 := by decide +kernel
private theorem fibres1 (a:Fin 3) (p:ℕ) (hp:p.Prime) (hd:p∣21) (j:ZMod 21) :
    ∑ l:Fin p,t1 a (j+(l:ℕ) • ((21/p:ℕ):ZMod 21))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<21) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre1_3 a j
  · exact fibre1_7 a j
def FD1 := weightedPunct (scalarKernel id) t1 W1
def FS1 := weightedPunct (scalarKernel Neg.neg) t1 W1
def μ1 : ℝ := ((∑ a,W1 a:ℤ):ℝ)/385539537240
def R1 : Raw 21 (TwirlIndex 21 (Fin 3) (NonzeroScalar 11)) μ1
    (fun h=>(orbitSum FD1 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*10))
    (fun h=>(orbitSum FS1 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*10)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t1 W1 385539537240 10 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym1 fibres1 nonneg1
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
instance : Nonempty (NonzeroScalar 13) := ⟨⟨1,by decide⟩⟩
def t2 (a:Fin 2) (j:ZMod 21) : ZMod 13 :=
  ((([[4, 1, 10, 3, 0, 4, 9, 11, 3, 12, 10, 10, 12, 3, 11, 9, 4, 0, 3, 10, 1], [7, 8, 5, 0, 9, 11, 6, 3, 12, 10, 4, 4, 10, 12, 3, 6, 11, 9, 0, 5, 8]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def W2 (a:Fin 2) : ℤ := ([68632726800, 163231628208]:List ℤ)[a.val]!
private theorem sym2 : ∀ a:Fin 2,∀ j:ZMod 21,t2 a (-j)=t2 a j := by decide +kernel
private theorem nonneg2 : ∀ a:Fin 2,0≤W2 a := by decide +kernel
private theorem fibre2_3 : ∀ a:Fin 2,∀ j:ZMod 21,∑ l:Fin 3,t2 a (j+(l:ℕ) • (7:ZMod 21))=0 := by decide +kernel
private theorem fibre2_7 : ∀ a:Fin 2,∀ j:ZMod 21,∑ l:Fin 7,t2 a (j+(l:ℕ) • (3:ZMod 21))=0 := by decide +kernel
private theorem fibres2 (a:Fin 2) (p:ℕ) (hp:p.Prime) (hd:p∣21) (j:ZMod 21) :
    ∑ l:Fin p,t2 a (j+(l:ℕ) • ((21/p:ℕ):ZMod 21))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<21) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre2_3 a j
  · exact fibre2_7 a j
def FD2 := weightedPunct (scalarKernel id) t2 W2
def FS2 := weightedPunct (scalarKernel Neg.neg) t2 W2
def μ2 : ℝ := ((∑ a,W2 a:ℤ):ℝ)/385539537240
def R2 : Raw 21 (TwirlIndex 21 (Fin 2) (NonzeroScalar 13)) μ2
    (fun h=>(orbitSum FD2 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*12))
    (fun h=>(orbitSum FS2 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*12)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t2 W2 385539537240 12 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym2 fibres2 nonneg2
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
def J (i:Fin 3) : Type :=
  match i.val with
  | 0 => TwirlIndex 21 (Fin 3) (Fin 2)
  | 1 => TwirlIndex 21 (Fin 3) (NonzeroScalar 11)
  | _ => TwirlIndex 21 (Fin 2) (NonzeroScalar 13)
instance (i:Fin 3) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 21 (Fin 3) (Fin 2)); infer_instance
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Fintype (TwirlIndex 21 (Fin 3) (NonzeroScalar 11)); infer_instance
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fintype (TwirlIndex 21 (Fin 2) (NonzeroScalar 13)); infer_instance
      · exact Fin.elim0 j
def μ (i:Fin 3) : ℝ :=
  match i.val with
  | 0 => μ0
  | 1 => μ1
  | _ => μ2
def D (i:Fin 3) : ZMod 21→ℤ :=
  match i.val with
  | 0 => FD0
  | 1 => FD1
  | _ => FD2
def S (i:Fin 3) : ZMod 21→ℤ :=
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
def R (i:Fin 3) : Raw 21 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 21 (TwirlIndex 21 (Fin 3) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*2)); exact R0
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Raw 21 (TwirlIndex 21 (Fin 3) (NonzeroScalar 11)) μ1 (fun h=>(orbitSum FD1 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*10)) (fun h=>(orbitSum FS1 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*10)); exact R1
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Raw 21 (TwirlIndex 21 (Fin 2) (NonzeroScalar 13)) μ2 (fun h=>(orbitSum FD2 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*12)) (fun h=>(orbitSum FS2 h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*12)); exact R2
      · exact Fin.elim0 j
private theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 3,μ i=(([23929743552, 129745438680, 231864355008]:List ℤ)[i.val]!:ℝ)/385539537240 := by
    intro i; fin_cases i
    · change μ0=(23929743552:ℝ)/385539537240
      unfold μ0
      rw [show (∑ a,W0 a)=23929743552 by decide +kernel]
      norm_num
    · change μ1=(129745438680:ℝ)/385539537240
      unfold μ1
      rw [show (∑ a,W1 a)=129745438680 by decide +kernel]
      norm_num
    · change μ2=(231864355008:ℝ)/385539537240
      unfold μ2
      rw [show (∑ a,W2 a)=231864355008 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
private theorem scalePos : ∀ i,0<scale i := by decide
private theorem scaleC : ∀ i,c i*scale i=60 := by decide
private theorem diffCert (v:ℕ) (hv:v∈(21:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=21) 385539537240 60 1 20) := by
  rw [show (21:ℕ).divisors={1,3,7,21} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem sumCert (v:ℕ) (hv:v∈(21:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (21:ℕ).divisors={1,3,7,21} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
def law : WheelPuncturedLaw.Law 21 (Sigma J) (1/20) := by
  have R' : Raw 21 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((385539537240:ℂ)*Fintype.card (UnitIndex 21)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 385539537240 60 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 385539537240 60 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed21
