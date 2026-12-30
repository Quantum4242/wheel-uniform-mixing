import WheelPuncturedRaw

noncomputable section
namespace WheelPuncturedAggregate
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedRaw
variable {N:ℕ} [NeZero N]
variable {I:Type} [Fintype I]

def total (F:I→ZMod N→ℤ) (c:I→ℤ) (h:ZMod N) : ℤ :=
  ∑ i,c i*F i h

theorem orbit_total (F:I→ZMod N→ℤ) (c:I→ℤ) (h:ZMod N) :
    (orbitSum (total F c) h:ℂ)=∑ i,(c i:ℂ)*(orbitSum (F i) h:ℂ) := by
  unfold orbitSum total
  push_cast
  rw [sum_comm]
  simp_rw [mul_sum]

theorem sum_moments (F:I→ZMod N→ℤ) (c scale:I→ℤ) (L common:ℤ)
    (hL:0<L) (hC:0<common) (hs:∀ i,0<scale i) (hc:∀ i,c i*scale i=common)
    (h:ZMod N) :
    (∑ i,(orbitSum (F i) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale i:ℂ)))=
      (orbitSum (total F c) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(common:ℂ)) := by
  rw [orbit_total,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  have hU : (Fintype.card (UnitIndex N):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hC' : (common:ℂ)≠0 := by exact_mod_cast hC.ne'
  have hs' : (scale i:ℂ)≠0 := by exact_mod_cast (hs i).ne'
  have he : (c i:ℂ)*(scale i:ℂ)=common := by exact_mod_cast hc i
  field_simp
  linear_combination (orbitSum (F i) h:ℂ)*(-he)

def target (L common num den:ℤ) (h:ZMod N) : ℤ :=
  if h=0 then den*L*common*((N:ℤ)-1) else -(num*L*common)

theorem target_unit (L common num den:ℤ) (u:UnitIndex N) (h:ZMod N) :
    target L common num den ((u:ZMod N)*h)=target L common num den h := by
  have he : (u:ZMod N)*h=0↔h=0 := by
    constructor
    · intro hz; exact u.isUnit.mul_left_cancel (by simpa using hz)
    · rintro rfl; simp
  simp only [target,he]

theorem allDiff (F:I→ZMod N→ℤ) (c scale:I→ℤ) (L common num den:ℤ)
    (hL:0<L) (hC:0<common) (hden:0<den) (hs:∀ i,0<scale i)
    (hc:∀ i,c i*scale i=common)
    (hagg:∀ v∈N.divisors,aggregate v (fun h=>den*total F c h)=aggregate v (target (N:=N) L common num den))
    (h:ZMod N) (hh:h≠0) :
    (∑ i,(orbitSum (F i) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale i:ℂ)))=
      -((num:ℝ)/(den:ℝ):ℂ) := by
  rw [sum_moments F c scale L common hL hC hs hc]
  have he := orbit_target (fun h=>den*total F c h) (target L common num den)
      (target_unit L common num den) hagg h
  have hm : orbitSum (fun h=>den*total F c h) h=den*orbitSum (total F c) h := by simp [orbitSum,mul_sum]
  rw [hm,target,if_neg hh] at he
  have he' : (den:ℂ)*(orbitSum (total F c) h:ℂ)=
      (Fintype.card (UnitIndex N):ℂ)*(-((num:ℂ)*(L:ℂ)*(common:ℂ))) := by exact_mod_cast he
  have hU : (Fintype.card (UnitIndex N):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  have hl : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hco : (common:ℂ)≠0 := by exact_mod_cast hC.ne'
  have hd : (den:ℂ)≠0 := by exact_mod_cast hden.ne'
  push_cast
  field_simp
  linear_combination he'

theorem allSum (F:I→ZMod N→ℤ) (c scale:I→ℤ) (L common:ℤ)
    (hL:0<L) (hC:0<common) (hs:∀ i,0<scale i)
    (hc:∀ i,c i*scale i=common)
    (hagg:∀ v∈N.divisors,aggregate v (total F c)=0)
    (h:ZMod N) :
    (∑ i,(orbitSum (F i) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale i:ℂ)))=0 := by
  rw [sum_moments F c scale L common hL hC hs hc]
  have he := orbit_target (total F c) (fun _=>0) (by simp)
    (fun v hv=>by simpa [aggregate] using hagg v hv) h
  simp [he]

theorem aggregate_total (F:I→ZMod N→ℤ) (c:I→ℤ) (v:ℕ) :
    aggregate v (total F c)=∑ i,c i*aggregate v (F i) := by
  unfold aggregate total
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp_all

#print axioms allDiff
#print axioms allSum
#print axioms aggregate_total
end WheelPuncturedAggregate
