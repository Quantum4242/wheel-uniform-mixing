import WheelPuncturedAggregate
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed35
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def t0 (a:Fin 8) (j:ZMod 35) : ZMod 6 :=
  ((([[4, 3, 0, 5, 0, 1, 3, 4, 1, 4, 3, 3, 2, 5, 0, 0, 5, 1, 1, 5, 0, 0, 5, 2, 3, 3, 4, 1, 4, 3, 1, 0, 5, 0, 3], [2, 5, 2, 2, 4, 2, 4, 4, 1, 4, 5, 3, 4, 1, 4, 1, 0, 4, 4, 0, 1, 4, 1, 4, 3, 5, 4, 1, 4, 4, 2, 4, 2, 2, 5], [2, 3, 1, 3, 0, 0, 0, 5, 5, 5, 2, 4, 0, 1, 0, 3, 0, 3, 3, 0, 3, 0, 1, 0, 4, 2, 5, 5, 5, 0, 0, 0, 3, 1, 3], [4, 2, 3, 3, 5, 1, 0, 3, 5, 5, 5, 0, 1, 4, 4, 1, 2, 5, 5, 2, 1, 4, 4, 1, 0, 5, 5, 5, 3, 0, 1, 5, 3, 3, 2], [0, 3, 5, 0, 1, 1, 4, 4, 3, 3, 0, 2, 3, 0, 5, 2, 0, 3, 3, 0, 2, 5, 0, 3, 2, 0, 3, 3, 4, 4, 1, 1, 0, 5, 3], [2, 0, 3, 2, 4, 4, 5, 4, 4, 1, 5, 4, 4, 4, 4, 5, 0, 3, 3, 0, 5, 4, 4, 4, 4, 5, 1, 4, 4, 5, 4, 4, 2, 3, 0], [4, 2, 4, 4, 4, 0, 0, 3, 1, 3, 1, 1, 1, 3, 4, 0, 4, 2, 2, 4, 0, 4, 3, 1, 1, 1, 3, 1, 3, 0, 0, 4, 4, 4, 2], [0, 1, 3, 2, 4, 0, 2, 2, 1, 4, 3, 4, 3, 2, 1, 0, 2, 5, 5, 2, 0, 1, 2, 3, 4, 3, 4, 1, 2, 2, 0, 4, 2, 3, 1]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def W0 (a:Fin 8) : ℤ := ([860049056, 793943362, 361787441, 1131996221, 88814822, 22502905, 173729730, 337787063]:List ℤ)[a.val]!
private theorem sym0 : ∀ a:Fin 8,∀ j:ZMod 35,t0 a (-j)=t0 a j := by decide +kernel
private theorem nonneg0 : ∀ a:Fin 8,0≤W0 a := by decide +kernel
private theorem fibre0_5 : ∀ a:Fin 8,∀ j:ZMod 35,∑ l:Fin 5,t0 a (j+(l:ℕ) • (7:ZMod 35))=0 := by decide +kernel
private theorem fibre0_7 : ∀ a:Fin 8,∀ j:ZMod 35,∑ l:Fin 7,t0 a (j+(l:ℕ) • (5:ZMod 35))=0 := by decide +kernel
private theorem fibres0 (a:Fin 8) (p:ℕ) (hp:p.Prime) (hd:p∣35) (j:ZMod 35) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((35/p:ℕ):ZMod 35))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<35) hd
  have hp2:=hp.two_le
  have he:p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl
  · exact fibre0_5 a j
  · exact fibre0_7 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/3770610600
def R0 : Raw 35 (TwirlIndex 35 (Fin 8) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 3770610600 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
def J (i:Fin 1) : Type :=
  match i.val with
  | _ => TwirlIndex 35 (Fin 8) (Fin 2)
instance (i:Fin 1) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 35 (Fin 8) (Fin 2)); infer_instance
  · exact Fin.elim0 j
def μ (i:Fin 1) : ℝ :=
  match i.val with
  | _ => μ0
def D (i:Fin 1) : ZMod 35→ℤ :=
  match i.val with
  | _ => FD0
def S (i:Fin 1) : ZMod 35→ℤ :=
  match i.val with
  | _ => FS0
def scale (i:Fin 1) : ℤ :=
  match i.val with
  | _ => 2
def c (i:Fin 1) : ℤ :=
  match i.val with
  | _ => 1
def R (i:Fin 1) : Raw 35 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 35 (TwirlIndex 35 (Fin 8) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*2)); exact R0
  · exact Fin.elim0 j
private theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 1,μ i=(([3770610600]:List ℤ)[i.val]!:ℝ)/3770610600 := by
    intro i; fin_cases i
    · change μ0=(3770610600:ℝ)/3770610600
      unfold μ0
      rw [show (∑ a,W0 a)=3770610600 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
private theorem scalePos : ∀ i,0<scale i := by decide
private theorem scaleC : ∀ i,c i*scale i=2 := by decide
private theorem diffCert (v:ℕ) (hv:v∈(35:ℕ).divisors) : aggregate v (fun h=>20*total D c h)=aggregate v (target (N:=35) 3770610600 2 1 20) := by
  rw [show (35:ℕ).divisors={1,5,7,35} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem sumCert (v:ℕ) (hv:v∈(35:ℕ).divisors) : aggregate v (total S c)=0 := by
  rw [show (35:ℕ).divisors={1,5,7,35} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> decide +kernel
def law : WheelPuncturedLaw.Law 35 (Sigma J) (1/20) := by
  have R' : Raw 35 (Sigma J) 1
      (fun h=>∑ i,(orbitSum (D i) h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*(scale i:ℂ)))
      (fun h=>∑ i,(orbitSum (S i) h:ℂ)/((3770610600:ℂ)*Fintype.card (UnitIndex 35)*(scale i:ℂ))) := by
    simpa only [mass] using gather R
  apply finish R'
  · intro h hh
    simpa [Complex.ofReal_div] using allDiff D c scale 3770610600 2 1 20 (by decide) (by decide) (by decide) scalePos scaleC diffCert h hh
  · intro h
    exact allSum S c scale 3770610600 2 (by decide) (by decide) scalePos scaleC sumCert h

#print axioms law
end WheelPuncturedSeed35
