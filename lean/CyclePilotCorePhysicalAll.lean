import CyclePilotCoreSeedFamily
import CyclePilotExcessHasMargin

/-! Arbitrary odd exponents and an arbitrary number of distinct primes
in the three core families. Only the excesses 1, 3 and 5 require seeds. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotRadical CyclePilotCoreFiniteRetarget CyclePilotExcessGeometry
variable {m : ℕ} [NeZero m]

private theorem small_factors (ho : Odd m) (hd : 3∣m) (hf : 5∣m ∨ 7∣m) :
    let a := ∏ p∈m.primeFactors with p<11,p
    a=15 ∨ a=21 ∧ ¬5∣m ∨ a=105 := by
  have h2 : ¬2∣m := fun h=>Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h)
  have he : m.primeFactors.filter (· < 11)=
      insert 3 ((if 5∣m then {5} else ∅) ∪ (if 7∣m then {7} else ∅) : Finset ℕ) := by
    ext p
    have hsmall : p.Prime ∧ p<11 ↔ p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      by_cases h : p<11
      · interval_cases p <;> decide
      · omega
    simp only [mem_filter,Nat.mem_primeFactors_of_ne_zero (NeZero.ne m),mem_insert,mem_union]
    rw [and_right_comm,hsmall]
    split_ifs <;> simp only [mem_singleton,notMem_empty] <;> grind
  dsimp only
  rw [he]
  split_ifs <;> norm_num <;> tauto

private theorem of_seed {n a : ℕ} [NeZero n] (hs : Seed a) (ha : a∣105^2)
    (S : Finset ℕ) (hp : ∀ p∈S,p.Prime ∧ 11≤p) (hn : n=a*∏ p∈S,p) :
    HasMargin n (1/9) ∅ := by
  have h : Fresh 11 a S := by
    intro p hmem
    obtain ⟨pp,h11⟩ := hp p hmem
    have cop (q : ℕ) (hq : q.Prime) (h : q<11) : q.Coprime p :=
      (Nat.coprime_primes hq pp).mpr (by omega)
    have hc : Nat.Coprime 105 p :=
      ((cop 3 (by decide) (by decide)).mul_left (cop 5 (by decide) (by decide))).mul_left
        (cop 7 (by decide) (by decide))
    exact ⟨pp,h11,(hc.pow_left 2).coprime_dvd_left ha⟩
  simpa [Budget] using hs S h hn

theorem margin_core (ho : Odd m) (hd : 3∣m) (hf : 5∣m ∨ 7∣m) :
    HasMargin m (1/9) ∅ := by
  let S := m.primeFactors.filter (fun p=>¬p<11)
  have hp : ∀ p∈S,p.Prime ∧ 11≤p := by
    intro p h
    obtain ⟨hmem,hge⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primeFactors.mp hmem).1,le_of_not_gt hge⟩
  let a := ∏ p∈m.primeFactors with p<11,p
  have ha : radical m=a*∏ p∈S,p :=
    (prod_filter_mul_prod_filter_not m.primeFactors (· < 11) (fun p=>p)).symm
  have hc : a=15 ∨ a=21 ∧ ¬5∣m ∨ a=105 := small_factors ho hd hf
  obtain ⟨h45,h63,h75,h105,h315,h525⟩ := seeds
  have hr : HasMargin (radical m) (1/9) ∅ := by
    rcases hc with e|⟨e,_⟩|e <;> rw [e] at ha
    · exact of_seed seed15 (by decide) S hp ha
    · exact of_seed seed21 (by decide) S hp ha
    · exact of_seed h105 (by decide) S hp ha
  have hm : 1<m := lt_of_lt_of_le (by decide : 1<3) (Nat.le_of_dvd (NeZero.pos m) hd)
  by_cases he : 7≤excess m
  · exact excess_radical hm ho he (by norm_num) (by norm_num) hr
  have hfac := (excess_mul_radical m).symm
  obtain ⟨j,hj⟩ := excess_odd ho
  have hx : excess m=1 ∨ excess m=3 ∨ excess m=5 := by omega
  rcases hx with h|h|h
  · rw [h,one_mul] at hfac
    exact HasMargin.congr hfac.symm hr
  · rw [h,ha,←mul_assoc] at hfac
    rcases hc with e|⟨e,_⟩|e <;> rw [e] at hfac
    · exact of_seed h45 (by decide) S hp hfac
    · exact of_seed h63 (by decide) S hp hfac
    · exact of_seed h315 (by decide) S hp hfac
  · rw [h,ha,←mul_assoc] at hfac
    rcases hc with e|⟨e,hn⟩|e <;> rw [e] at hfac
    · exact of_seed h75 (by decide) S hp hfac
    · exact False.elim (hn ⟨_,by rw [hfac,mul_assoc]⟩)
    · exact of_seed h525 (by decide) S hp hfac

theorem finiteUniform_double_core (ho : Odd m) (h : 15∣m ∨ 21∣m) :
    residueLaw (2*m) := by
  have hd : 3∣m := h.elim (dvd_trans (by decide)) (dvd_trans (by decide))
  have hf : 5∣m ∨ 7∣m := h.imp (dvd_trans (by decide)) (dvd_trans (by decide))
  exact (margin_core ho hd hf).physical (Nat.le_of_dvd (NeZero.pos m) hd) ho (by norm_num)

#print axioms margin_core
#print axioms finiteUniform_double_core
end CyclePilotCoreEnvelope
