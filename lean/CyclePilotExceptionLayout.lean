import CyclePilotExceptionArray
import CyclePilotResiduePhysical

/-! The symmetric exception layout can be used abstractly, independently
of which prime-axis symmetric subsets were chosen. The central column is
exactly their compensating sum. -/
noncomputable section
set_option maxHeartbeats 400000
namespace CyclePilotExceptionLayout
open scoped BigOperators
open Finset CyclePilotPrimeIntroCRT CyclePilotExceptionArray CyclePilotResidueBlock
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]
variable {R K : Type} [Fintype R] [Fintype K]
abbrev Column (R K : Type) := (Unit ⊕ (K×Fin 2)) ⊕ R
abbrev central : Column R K := Sum.inl (Sum.inl ())
abbrev ordinary (k : K) (b : Fin 2) : Column R K := Sum.inl (Sum.inr (k,b))
abbrev regular (r : R) : Column R K := Sum.inr r

structure Layout (p : ℕ) (R K : Type) where
  coord : Column R K ≃ ZMod p
  center_zero : coord central=0
  ordinary_neg : ∀ k, coord (ordinary k 1)= -coord (ordinary k 0)
  regular_neg : ∀ r, ∃ r',coord (regular r')= -coord (regular r)

variable {A : Type*} [AddCommGroup A]

def form (g : ZMod m→A) (v : K→ZMod m→A) (i : ZMod m) : Column R K→A
  | Sum.inl (Sum.inl _) => -(Fintype.card R • g i) - ∑ k,(v k i+v k (-i))
  | Sum.inl (Sum.inr (k,b)) => if b=0 then v k i else v k (-i)
  | Sum.inr _ => g i

theorem form_harmonic (g : ZMod m→A) (v : K→ZMod m→A)
    (hg : Harmonic g) (hv : ∀ k,Harmonic (v k)) (b : Column R K) :
    Harmonic (fun i=>form g v i b) := by
  intro r hr hd j
  have hvr (k : K) : ∑ l : Fin r, v k (-(j+(l:ℕ) • ((m/r:ℕ):ZMod m)))=0 := by
    have h := neg_shift_fibre_zero r (((m/r:ℕ):ZMod m)) (v k) (hv k r hr hd) (-j)
    simpa [neg_add,sub_eq_add_neg,add_comm] using h
  rcases b with (u|kb)|r'
  · cases u
    simp only [form,sum_sub_distrib,sum_neg_distrib]
    rw [← smul_sum,hg r hr hd j,nsmul_zero,neg_zero,sum_comm]
    simp only [zero_sub,neg_eq_zero]
    apply sum_eq_zero
    intro k _
    rw [sum_add_distrib,hv k r hr hd j,hvr k,zero_add]
  · rcases kb with ⟨k,b⟩
    by_cases hb:b=0
    · simpa only [form,hb,ite_true] using hv k r hr hd j
    · simpa only [form,hb,ite_false] using hvr k
  · exact hg r hr hd j

theorem row_sum (g : ZMod m→A) (v : K→ZMod m→A) (i : ZMod m) :
    ∑ b : Column R K,form g v i b=0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [form,Fin.sum_univ_two]

theorem array_reflect (L : Layout p R K) (g : ZMod m→A) (v : K→ZMod m→A)
    (hg : ∀ i,g (-i)=g i) (i : ZMod m) (b : ZMod p) :
    form g v (-i) (L.coord.symm (-b))=form g v i (L.coord.symm b) := by
  obtain ⟨x,rfl⟩ := L.coord.surjective b
  rw [Equiv.symm_apply_apply]
  rcases x with (u|⟨k,f⟩)|r
  · cases u
    rw [show -(L.coord central) = L.coord central by rw [L.center_zero,neg_zero],
      Equiv.symm_apply_apply]
    simp only [form,hg,neg_neg,add_comm (v _ (-i)) (v _ i)]
  · fin_cases f
    · change form g v (-i) (L.coord.symm (-L.coord (ordinary k 0)))=form g v i (ordinary k 0)
      rw [← L.ordinary_neg k,Equiv.symm_apply_apply]
      simp [form]
    · change form g v (-i) (L.coord.symm (-L.coord (ordinary k 1)))=form g v i (ordinary k 1)
      rw [L.ordinary_neg k,neg_neg,Equiv.symm_apply_apply]
      simp [form]
  · obtain ⟨r',hr⟩ := L.regular_neg r
    rw [← hr,Equiv.symm_apply_apply]
    exact hg i

theorem actual_sound (hm : 1<m) (hp : p.Prime) (ho : Odd (m*p)) (hc : m.Coprime p)
    (L : Layout p R K) (g : ZMod m→A) (v : K→ZMod m→A)
    (hg : ∀ i,g (-i)=g i) (hgf : Harmonic g) (hv : ∀ k,Harmonic (v k)) :
    CyclePilotCharacterWindow.sound CyclePilotCorrelation.lam
      (fun x : ZMod (m*p)=>form g v (crt hc x).1 (L.coord.symm (crt hc x).2)) := by
  apply column_array_sound hm hp ho hc (fun i b=>form g v i (L.coord.symm b))
  · exact array_reflect L g v hg
  · intro j; exact form_harmonic g v hgf hv _
  · intro i
    exact (Equiv.sum_comp L.coord.symm (form g v i)).trans (row_sum g v i)

#print axioms form_harmonic
#print axioms row_sum
#print axioms array_reflect
#print axioms actual_sound
end CyclePilotExceptionLayout

