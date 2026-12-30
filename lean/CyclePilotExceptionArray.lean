import CyclePilotPrimeIntroCRT

/-! Constructive compensating exceptional row. No continuous angle lift
or division by two is needed in the phase group. -/
noncomputable section
namespace CyclePilotExceptionArray
open scoped BigOperators
open Finset CyclePilotPrimeIntroCRT
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)] {A : Type*} [AddCommGroup A]

def rawCol (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (i : ZMod m) (b : ZMod p) : A := if b∈R then g i else v b i

def compensated (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (i : ZMod m) (b : ZMod p) : A :=
  if b=0 then -(∑ c : ZMod p, if c=0 then 0 else rawCol R g v i c) else rawCol R g v i b

theorem raw_harmonic (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (hg : Harmonic g) (hv : ∀ b,Harmonic (v b)) (b : ZMod p) :
    Harmonic (fun i=>rawCol R g v i b) := by
  by_cases h:b∈R
  · simpa [rawCol,h] using hg
  · simpa [rawCol,h] using hv b

theorem harmonic_sum {I : Type*} [Fintype I] (f : I→ZMod m→A)
    (hf : ∀ j,Harmonic (f j)) : Harmonic (fun x=>∑ j,f j x) := by
  intro r hr hm i
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  exact hf j r hr hm i

theorem compensated_harmonic (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (hg : Harmonic g) (hv : ∀ b,Harmonic (v b)) (b : ZMod p) :
    Harmonic (fun i=>compensated R g v i b) := by
  by_cases hb:b=0
  · have hs : Harmonic (fun i=>∑ c : ZMod p, if c=0 then 0 else rawCol R g v i c) := by
      apply harmonic_sum
      intro j
      by_cases hj:j=0
      · intro r hr hd i
        simp [hj]
      · simpa [hj] using raw_harmonic R g v hg hv j
    intro r hr hd i
    simp only [compensated,hb,ite_true,sum_neg_distrib,hs r hr hd i,neg_zero]
  · simpa [compensated,hb] using raw_harmonic R g v hg hv b

theorem compensated_row (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (i : ZMod m) : ∑ b,compensated R g v i b=0 := by
  classical
  have hsplit : ∀ b,
      compensated R g v i b=(if b=0 then -(∑ c : ZMod p, if c=0 then 0 else rawCol R g v i c) else 0)
        +(if b=0 then 0 else rawCol R g v i b) := by
    intro b
    by_cases hb:b=0 <;> simp [compensated,hb]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  simp

theorem raw_reflect (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (hR : ∀ b, -b∈R ↔ b∈R) (hg : ∀ i,g (-i)=g i)
    (hv : ∀ i b,v (-b) (-i)=v b i) (i : ZMod m) (b : ZMod p) :
    rawCol R g v (-i) (-b)=rawCol R g v i b := by
  simp [rawCol,hR,hg,hv]

theorem compensated_reflect (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (hR : ∀ b, -b∈R ↔ b∈R) (hg : ∀ i,g (-i)=g i)
    (hv : ∀ i b,v (-b) (-i)=v b i) (i : ZMod m) (b : ZMod p) :
    compensated R g v (-i) (-b)=compensated R g v i b := by
  by_cases hb:b=0
  · subst b
    simp only [neg_zero,compensated,ite_true,neg_inj]
    calc
      _ = ∑ c : ZMod p, if -c=0 then 0 else rawCol R g v (-i) (-c) :=
        ((Equiv.sum_comp (Equiv.neg (ZMod p)) (fun c=>if c=0 then 0 else rawCol R g v (-i) c))).symm
      _ = _ := by simp [raw_reflect R g v hR hg hv]
  · simp [compensated,hb,raw_reflect R g v hR hg hv]

theorem compensated_sound (hm : 1<m) (hp : p.Prime) (ho : Odd (m*p)) (hc : m.Coprime p)
    (R : Finset (ZMod p)) (g : ZMod m→A) (v : ZMod p→ZMod m→A)
    (hR : ∀ b, -b∈R ↔ b∈R) (hg : ∀ i,g (-i)=g i)
    (hv : ∀ i b,v (-b) (-i)=v b i) (hgf : Harmonic g) (hvf : ∀ b,Harmonic (v b)) :
    CyclePilotCharacterWindow.sound CyclePilotCorrelation.lam
      (fun x : ZMod (m*p)=>compensated R g v (crt hc x).1 (crt hc x).2) := by
  exact column_array_sound hm hp ho hc (compensated R g v)
    (compensated_reflect R g v hR hg hv)
    (compensated_harmonic R g v hgf hvf)
    (compensated_row R g v)

#print axioms harmonic_sum
#print axioms compensated_harmonic
#print axioms compensated_row
#print axioms compensated_reflect
#print axioms compensated_sound
end CyclePilotExceptionArray
