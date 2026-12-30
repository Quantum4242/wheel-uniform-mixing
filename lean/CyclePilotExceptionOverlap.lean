import CyclePilotPrimeIntroCRT

/-! Exact finite overlap and exceptional-midpoint counting for one new
prime axis, via translations and multiplicative nonzero permutations. -/
namespace CyclePilotExceptionOverlap
open scoped BigOperators
open Finset
variable {p : ℕ} [NeZero p]

def overlap (R : Finset (ZMod p)) (h : ZMod p) : ℕ :=
  ∑ x, if x∈R ∧ x+h∈R then 1 else 0

theorem member_sum (R : Finset (ZMod p)) :
    (∑ x : ZMod p, if x∈R then (1:ℕ) else 0)=R.card := by
  rw [sum_boole]
  simp

theorem overlap_zero (R : Finset (ZMod p)) : overlap R 0=R.card := by
  simpa [overlap] using member_sum R

theorem overlap_total (R : Finset (ZMod p)) : ∑ h, overlap R h=R.card*R.card := by
  unfold overlap
  rw [sum_comm]
  have hh (x : ZMod p) :
      ∑ h : ZMod p, (if x∈R ∧ x+h∈R then (1:ℕ) else 0) = if x∈R then R.card else 0 := by
    by_cases hx:x∈R
    · simp only [hx,true_and,ite_true]
      exact (Equiv.sum_comp (Equiv.addLeft x) (fun y=>if y∈R then (1:ℕ) else 0)).trans (member_sum R)
    · simp [hx]
  simp_rw [hh]
  rw [← Finset.sum_filter]
  simp

theorem overlap_nonzero_total (R : Finset (ZMod p)) :
    (∑ h ∈ (Finset.univ : Finset (ZMod p)).erase 0,overlap R h) + R.card=R.card*R.card := by
  nth_rw 1 [← overlap_zero R]; rw [sum_erase_add _ _ (Finset.mem_univ _),overlap_total]

variable [Fact p.Prime]

abbrev Nonzero := {a : ZMod p // a≠0}

def scalePerm (h : ZMod p) (hz : h≠0) : Nonzero (p:=p) ≃ Nonzero (p:=p) :=
  Equiv.subtypeEquiv (Equiv.mulRight₀ h hz) (fun a=>by
    change a≠0 ↔ a*h≠0
    simp [hz])

theorem twirl_overlap (R : Finset (ZMod p)) (h : ZMod p) (hz : h≠0) :
    (∑ u : Nonzero (p:=p),overlap R (u.val*h)) + R.card=R.card*R.card := by
  have he := Equiv.sum_comp (scalePerm h hz) (fun u=>overlap R u.val)
  change (∑ u : Nonzero (p:=p),overlap R (u.val*h))=∑ u : Nonzero (p:=p),overlap R u.val at he
  rw [he,← Finset.sum_subtype ((Finset.univ : Finset (ZMod p)).erase 0) (by simp) (overlap R)]
  exact overlap_nonzero_total R

theorem twirl_exception (R : Finset (ZMod p)) (h : ZMod p) (hz : h≠0)
    (hR : (0:ZMod p)∉R) :
    (∑ u : Nonzero (p:=p), if u.val*h∈R then (0:ℕ) else 1)+R.card=p-1 := by
  have he := Equiv.sum_comp (scalePerm h hz) (fun u=>if u.val∈R then (0:ℕ) else 1)
  change (∑ u : Nonzero (p:=p), if u.val*h∈R then (0:ℕ) else 1)=
      ∑ u : Nonzero (p:=p), if u.val∈R then 0 else 1 at he
  rw [he,← Finset.sum_subtype ((Finset.univ : Finset (ZMod p)).erase 0) (by simp)
    (fun x=>if x∈R then (0:ℕ) else 1)]
  have hr : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (if x∈R then (1:ℕ) else 0)=R.card := by
    have ha := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) (fun x=>if x∈R then (1:ℕ) else 0) (Finset.mem_univ 0)
    simpa [hR,member_sum] using ha
  rw [← hr,← sum_add_distrib]
  simp_rw [show ∀ x : ZMod p,(if x∈R then (0:ℕ) else 1)+(if x∈R then 1 else 0)=1 by intro x; split_ifs <;> rfl]
  simp [ZMod.card]

#print axioms overlap_total
#print axioms twirl_overlap
#print axioms twirl_exception
end CyclePilotExceptionOverlap
