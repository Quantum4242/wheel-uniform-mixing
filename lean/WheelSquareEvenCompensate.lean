import WheelSquareEvenCategory
import WheelSquareEvenAssembly
import WheelSectorCriterion

noncomputable section
namespace WheelSquareEvenCompensate
open scoped BigOperators
open Finset WheelPhaseLaw WheelMeasureLaw WheelOddFamilies WheelSquareCompensate WheelSquareEvenAssembly WheelSquareTag WheelSectorCriterion WheelSectorPhaseLaw
open CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotEvenGapCount
set_option maxHeartbeats 1500000
variable {m:ℕ} [NeZero (2*m)] {A B:Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B] [AddCommGroup B]
variable (S:SectorPack (n:=2*m) (A:=A) (B:=B))
private theorem even_coh (c d:ℝ) (i j:ZMod (2*m)) (hpar:i.val%2=j.val%2) (hne:lam i≠lam j) :
    coherence c d (S.f i-S.f j)=c := by
  have h := sub_ne_zero.mpr (S.hsep i j hpar hne)
  by_cases hi:i.val%2=0
  · have hj:j.val%2=0 := hpar.symm.trans hi
    have hf:(S.f i-S.f j).2=0 := by simp [S.hEven i hi,S.hEven j hj]
    have hg:(S.f i-S.f j).1≠0 := by intro h0; apply h; exact Prod.ext h0 hf
    simp only [coherence,hf,hg,if_true,if_false]
  · have hj:j.val%2≠0 := fun hz=>hi (hpar.trans hz)
    have hf:(S.f i-S.f j).1=0 := by simp [S.hOdd i hi,S.hOdd j hj]
    have hg:(S.f i-S.f j).2≠0 := by intro h0; apply h; exact Prod.ext hf h0
    simp only [coherence,hf,hg,if_true,if_false]
private theorem opposite_coh (c d:ℝ) (i j:ZMod (2*m)) (hpar:i.val%2≠j.val%2) :
    coherence c d (S.f i-S.f j)=if i=S.a∨i= -S.a∨j=S.a∨j= -S.a then c else d := by
  have hne : ¬(S.f i=0∧S.f j=0) := by
    rintro ⟨h1,h2⟩
    apply hpar
    rcases (S.hzero i).mp h1 with h1|h1 <;> rcases (S.hzero j).mp h2 with h2|h2 <;> rw [h1,h2] <;> simp [S.hap]
  have he : (i=S.a∨i= -S.a∨j=S.a∨j= -S.a) ↔ S.f i=0∨S.f j=0 := by rw [S.hzero,S.hzero]; tauto
  by_cases hi:i.val%2=0
  · have hj:j.val%2≠0 := fun hz=>hpar (hi.trans hz.symm)
    have h1 := S.hEven i hi; have h2 := S.hOdd j hj
    have h3 : (S.f i).1=0↔S.f i=0 := ⟨fun h=>Prod.ext h h1,fun h=>congrArg Prod.fst h⟩
    have h4 : (S.f j).2=0↔S.f j=0 := ⟨fun h=>Prod.ext h2 h,fun h=>congrArg Prod.snd h⟩
    by_cases hz:S.f i=0 <;> by_cases hw:S.f j=0 <;> simp [coherence,h1,h2,h3,h4,he,hz,hw] at hne ⊢
  · have hj:j.val%2=0 := by
      have h1:=Nat.mod_lt i.val (by decide:0<2); have h2:=Nat.mod_lt j.val (by decide:0<2); omega
    have h1 := S.hOdd i hi; have h2 := S.hEven j hj
    have h3 : (S.f i).2=0↔S.f i=0 := ⟨fun h=>Prod.ext h1 h,fun h=>congrArg Prod.snd h⟩
    have h4 : (S.f j).1=0↔S.f j=0 := ⟨fun h=>Prod.ext h h2,fun h=>congrArg Prod.fst h⟩
    by_cases hz:S.f i=0 <;> by_cases hw:S.f j=0 <;> simp [coherence,h1,h2,h3,h4,he,hz,hw] at hne ⊢

/-- The correction makes each nonzero sector character moment exactly
independent of the displacement of its integer clock tag. -/
theorem blend_coherence (c d ρ a b:ℝ) (hc:c≠0) (hρ:ρ≠0) (hb:b≠0)
    (ha:a=4*c*(1-1/ρ)) (x:A×B) (hx:x≠0) (e:Bool) :
    b*coherence (c/(b*ρ)) (d/(b*ρ)) x*(if e then 1 else ρ)+
      a*coherence (1/4) (d/(4*c)) x*(if e then 1 else 0)=coherence c d x := by
  by_cases h1:x.1=0 <;> by_cases h2:x.2=0
  · exact False.elim (hx (Prod.ext h1 h2))
  all_goals cases e <;> simp [coherence,h1,h2,ha] <;> field_simp <;> ring

/-- Compensated clock distributions followed by the standard even-sector
readout. All dependence on the construction of the grid has been removed. -/
theorem from_two_laws {J K:Type} [Fintype J] [Fintype K]
    (hn:9≤2*m) (ha0:S.a.val%2=0) (B₀:ℝ) (hB₀:0≤B₀)
    (c d ρ a b:ℝ) (hc:c≠0) (hρ:ρ≠0) (hb:0<b)
    (ha:0≤a) (hab:b+a=1) (haeq:a=4*c*(1-1/ρ))
    (hneg:2+((2*m:ℕ)-4:ℝ)*c<0) (hodd:4*c+((2*m:ℕ)-6:ℝ)*d=0)
    (z:J→ClockPhase (2*m)) (u:K→ClockPhase (2*m)) (w:J→ℝ) (v:K→ℝ)
    (hw:∀ k,0≤w k) (hv:∀ k,0≤v k) (hw1:∑ k,w k=1) (hv1:∑ k,v k=1)
    (hz0:∀ j,j≠0→finiteMoment z w 0 j=0) (hu0:∀ j,j≠0→finiteMoment u v 0 j=0)
    (hzc:∀ i j,i≠0→j≠0→finiteMoment z w i j=
      (coherence (c/(b*ρ)) (d/(b*ρ)) (S.f i-S.f j):ℂ)*(if dLabel i=dLabel j then 1 else (ρ:ℂ)))
    (huc:∀ i j,i≠0→j≠0→finiteMoment u v i j=
      (coherence (1/4) (d/(4*c)) (S.f i-S.f j):ℂ)*(if dLabel i=dLabel j then 1 else 0)) :
    lateLaw (2*m) B₀ := by
  classical
  let zz : J⊕K→ClockPhase (2*m) := Sum.elim z u
  let ww : J⊕K→ℝ := Sum.elim (fun k=>b*w k) (fun k=>a*v k)
  have hww : ∀ k,0≤ww k := by rintro (k|k); exact mul_nonneg hb.le (hw k); exact mul_nonneg ha (hv k)
  have hww1 : ∑ k,ww k=1 := by
    rw [Fintype.sum_sum_type]
    simp only [ww,Sum.elim_inl,Sum.elim_inr,← mul_sum,hw1,hv1,mul_one,hab]
  have h0 (j:ZMod (2*m)) (hj:j≠0) : finiteMoment zz ww 0 j=0 := by
    dsimp only [zz,ww]; rw [blend_moment,hz0 j hj,hu0 j hj,mul_zero,mul_zero,add_zero]
  have hd (i j:ZMod (2*m)) (h:lam i=lam j) : dLabel i=dLabel j := by
    rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h
    · rw [h]
    · rw [h]; simp [dLabel,add_comm]
  have heq (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i=lam j) : finiteMoment zz ww i j=1 := by
    have hf : S.f i=S.f j := by
      rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h
      · rw [h]
      · rw [h,S.href]
    dsimp only [zz,ww]
    rw [blend_moment,hzc i j hi hj,huc i j hi hj,hf,sub_self,if_pos (hd i j h)]
    simp [coherence,hd i j h,← Complex.ofReal_add,hab]
  have hnon (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (hne:S.f i-S.f j≠0) :
      finiteMoment zz ww i j=(coherence c d (S.f i-S.f j):ℂ) := by
    dsimp only [zz,ww]; rw [blend_moment,hzc i j hi hj,huc i j hi hj]
    by_cases h:dLabel i=dLabel j
    · rw [if_pos h,if_pos h]
      have hh := blend_coherence (A:=A) (B:=B) c d ρ a b hc hρ hb.ne' haeq (S.f i-S.f j) hne true
      simp at hh
      simp only [mul_one]
      have hcast := congrArg Complex.ofReal hh
      push_cast at hcast
      simpa only [one_div, mul_assoc] using hcast
    · rw [if_neg h,if_neg h]
      have hh := blend_coherence (A:=A) (B:=B) c d ρ a b hc hρ hb.ne' haeq (S.f i-S.f j) hne false
      simp at hh
      simp only [mul_zero,add_zero,← mul_assoc]
      have hcast := congrArg Complex.ofReal hh
      push_cast at hcast
      simpa only [one_div, mul_assoc] using hcast
  apply from_moments hn S.a S.ha S.han S.hap ha0 B₀ hB₀ zz ww hww hww1 c d hneg hodd h0 heq
  · intro i j hi hj hne hp
    rw [hnon i j hi hj (sub_ne_zero.mpr (S.hsep i j hp hne)),even_coh S c d i j hp hne]
  · intro i j hi hj hp
    have hdiff:S.f i≠S.f j := by
      intro h
      have hz:S.f i=0 := by
        by_cases he:i.val%2=0
        · exact Prod.ext (by rw [h]; exact S.hOdd j (fun h=>hp (he.trans h.symm))) (S.hEven i he)
        · have hje:j.val%2=0 := by have := Nat.mod_lt i.val (by decide:0<2); have := Nat.mod_lt j.val (by decide:0<2); omega
          exact Prod.ext (S.hOdd i he) (by rw [h]; exact S.hEven j hje)
      have hz':S.f j=0 := h ▸ hz
      rcases (S.hzero i).mp hz with h1|h1 <;> rcases (S.hzero j).mp hz' with h2|h2 <;> rw [h1,h2] at hp <;> simp [S.hap] at hp
    rw [hnon i j hi hj (sub_ne_zero.mpr hdiff),opposite_coh S c d i j hp]
    split_ifs <;> rfl

#print axioms blend_coherence
#print axioms from_two_laws
end WheelSquareEvenCompensate
