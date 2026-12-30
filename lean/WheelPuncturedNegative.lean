import CyclePilotBalancedNegative
import WheelPuncturedRows

/-! Complete normalized negative balanced law for introduction of an
odd prime q>=11 not dividing the odd base. -/
noncomputable section
namespace WheelPuncturedNegative
open scoped BigOperators ComplexConjugate
open Finset AddChar CyclePilotPrimeIntroCRT CyclePilotBalancedArray CyclePilotBalancedArrayMask CyclePilotBalancedMoment CyclePilotBalancedMomentRows
open CyclePilotCoreRowLaw CyclePilotProductCharacters CyclePilotCharacterWindow
variable {m q : ℕ} [NeZero m] [Fact q.Prime] [NeZero (m*q)] {n : ℕ}

open CyclePilotBalancedNegative
theorem balanced_punctured (hm1 : 1<m) (hm : Odd m) (hq : 11≤q) (hc : m.Coprime q)
 :
    ∃ n : ℕ, Nonempty (WheelPuncturedRows.RowLaw (m*q) (U q×V q n)
      (fun h=>if (crt hc h).1=0 then -(((q:ℝ)*((m:ℝ)-1)-1)/((q:ℝ)-1)) else 0)) := by
  classical
  have hqodd := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have ho := hm.mul hqodd
  have hdiv := (Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm
  obtain ⟨f,hf,hfc,hfr,hinj,hzero⟩ := array_exists hm hq
  obtain ⟨n,C,hCc,hC,hCopp⟩ := CyclePilotFiniteScalarFilter.finite_vector_filter hm (by omega) hdiv
  have hCr (i : ZMod m) : C (-i)=C i := (hC _ _).2 (Or.inr rfl)
  let J := U q×V q n
  let w : ℝ := 1/(Fintype.card J:ℝ)
  have hcardU : Fintype.card (U q)=q-1 := by rw [Fintype.card_subtype_compl]; simp
  have hcard : (Fintype.card J:ℂ)=((q:ℂ)-1)*(Fintype.card (V q n):ℂ) := by
    dsimp [J]
    rw [Fintype.card_prod,hcardU]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q)]
    norm_num
  haveI : Nonempty J := ⟨(⟨1,one_ne_zero⟩,0)⟩
  have hpos : (0:ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hw : (w:ℂ)=1/(Fintype.card J:ℂ) := by simp [w]
  refine ⟨n,⟨⟨fun _=>w,phase hc f C,fun _=>by dsimp [w]; positivity,?_,
    phase_legal hm1 ho hc f C hf hfc hfr hCc hCr,phase_reflect hc f C hf hCr,?_,?_⟩⟩⟩
  · change ∑ a : J,w=1
    rw [sum_const,card_univ,nsmul_eq_mul]
    dsimp [w]
    field_simp [hpos.ne']
  · intro h hh
    have hrow : (∑ a:J,(w:ℂ)*∑ j,(phase hc f C a (j+h):ℂ)*conj (phase hc f C a j:ℂ)) =
        ((if (crt hc h).1=0 then -((q:ℝ)*((m:ℝ)-1)/((q:ℝ)-1)) else 0:ℝ):ℂ) := by
      simp_rw [diff_reindex]
      rw [normalized_reindex]
      by_cases ha:(crt hc h).1=0
      · have hb : (crt hc h).2≠0 := by
          intro he
          apply hh
          apply (crt hc).injective
          rw [map_zero]
          exact Prod.ext ha he
        rw [if_pos ha]
        simp_rw [ha,add_zero]
        rw [diff_axis_raw f C hC (double_zmod hqodd) hinj hzero _ hb,hw,hcard]
        simp only [ZMod.card]
        push_cast
        have hv : (Fintype.card (V q n):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
        have hqR : (1:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).one_lt
        have hq' : (q:ℂ)-1≠0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr hqR) : (q:ℝ)-1≠0)
        field_simp [hv,hq']
      · rw [if_neg ha,diff_nonzero_raw f C hC (double_zmod hm) (double_zmod hqodd) hf hinj _ ha,mul_zero,Complex.ofReal_zero]
    have hpoint : (∑ a:J,(w:ℂ)*((phase hc f C a h:ℂ)*conj (phase hc f C a 0:ℂ)))=
        if (crt hc h).1=0 then -(1/((q:ℂ)-1)) else 0 := by
      rw [←mul_sum]
      simp only [phase,map_zero,Prod.fst_zero,Prod.snd_zero]
      rw [sum_diff]
      have he : C (crt hc h).1=C 0 ↔ (crt hc h).1=0 := by simp [hC]
      simp only [he]
      by_cases ha:(crt hc h).1=0
      · have hb:(crt hc h).2≠0 := by
          intro he
          apply hh
          apply (crt hc).injective
          rw [map_zero]
          exact Prod.ext ha he
        simp only [ha,hzero,neg_zero,or_self,hb,if_false,if_true,mul_neg,mul_one]
        rw [hw,hcard]
        have hv : (Fintype.card (V q n):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
        have hqR : (1:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).one_lt
        have hq' : (q:ℂ)-1≠0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr hqR) : (q:ℝ)-1≠0)
        field_simp [hv,hq']
      · simp [ha]
    unfold WheelPuncturedLaw.D
    simp_rw [mul_sub,sum_sub_distrib]
    rw [hrow,hpoint]
    split_ifs <;> push_cast <;> ring
  · intro h
    have hrow : (∑ a:J,(w:ℂ)*∑ j,(phase hc f C a (j+h):ℂ)*(phase hc f C a j:ℂ))=0 := by
      simp_rw [sum_reindex]
      rw [normalized_reindex,sum_row_raw f C hCopp,mul_zero]
    have hpoint : (∑ a:J,(w:ℂ)*((phase hc f C a h:ℂ)*(phase hc f C a 0:ℂ)))=0 := by
      rw [←mul_sum]
      simp only [phase,map_zero,Prod.fst_zero,Prod.snd_zero]
      rw [sum_sum f C hCopp,mul_zero]
    unfold WheelPuncturedLaw.S
    simp_rw [mul_sub,sum_sub_distrib]
    rw [hrow,hpoint,sub_zero]

#print axioms balanced_punctured
end WheelPuncturedNegative
