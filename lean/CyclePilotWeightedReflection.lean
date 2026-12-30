import CyclePilotReflectionAxis

/-! Weighted nonsquare paired permutation with reciprocal ratio. -/
noncomputable section
namespace CyclePilotWeightedReflection
open Finset CyclePilotNonsquare CyclePilotReflectionAxis
variable {K : Type*} [Field K] [Fintype K]

theorem ratio_choice (hchar : ringChar K ≠ 2) (hcard : 11 ≤ Fintype.card K)
    (c : K) (hc : ¬IsSquare c) (hc0 : c ≠ 0) (hc1 : c ≠ -1) :
    ∃ r : K, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
      1+r*c ≠ 0 ∧ c+r ≠ 0 ∧ ¬IsSquare ((c+r)/(1+r*c)) := by
  classical
  obtain ⟨H,hH⟩ := chooseHalf (K := K) hchar
  let f : Pos H → K := fun x => c*x.val^2
  have hf : Function.Injective f := by
    intro x y h
    have he : x.val^2=y.val^2 := mul_left_cancel₀ hc0 h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh
    · exact Subtype.ext hh
    · have hp : H (-y.val) := hh ▸ x.property.2
      exact False.elim ((hH y.val y.property.1).1 hp y.property.2)
  let S : Finset K := univ.image f
  have hs : 5 ≤ S.card := by
    rw [show S.card=Fintype.card (Pos H) from by simp [S,card_image_of_injective _ hf]]
    have := card_axis H hH
    omega
  have hforbid : ({c,c⁻¹,-1} : Finset K).card ≤ 3 := by
    calc
      _ ≤ ({c⁻¹,-1} : Finset K).card + 1 := card_insert_le _ _
      _ ≤ ({-1} : Finset K).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ = 3 := by simp
  obtain ⟨t,ht,htb⟩ := exists_mem_notMem_of_card_lt_card (show ({c,c⁻¹,-1}:Finset K).card<S.card by omega)
  simp only [mem_insert,mem_singleton,not_or] at htb
  obtain ⟨x,_,hx⟩ := mem_image.mp ht
  have ht0 : t ≠ 0 := by rw [← hx]; exact mul_ne_zero hc0 (pow_ne_zero _ x.property.1)
  have htn : ¬ IsSquare t := by
    rw [← hx,isSquare_iff_exists_sq]
    rintro ⟨v,hv⟩
    exact noCross c v x.val hc x.property.1 hv.symm
  have ht1 : t ≠ 1 := fun h => htn (h ▸ IsSquare.one)
  have hcpos : c ≠ 1 := fun h=>hc (h ▸ IsSquare.one)
  have hd : t*c-1 ≠ 0 := by
    intro h
    apply htb.2.1
    rw [← one_div]
    apply (eq_div_iff hc0).2
    simpa using (sub_eq_zero.mp h)
  let r := (c-t)/(t*c-1)
  have hr : r*(t*c-1)=c-t := div_mul_cancel₀ _ hd
  have hr0 : r ≠ 0 := by
    intro h; rw [h,zero_mul] at hr
    exact htb.1 (sub_eq_zero.mp hr.symm).symm
  have hr1 : r ≠ 1 := by
    intro h; rw [h,one_mul] at hr
    have hz : (t-1)*(c+1)=0 := by linear_combination hr
    exact (mul_ne_zero (sub_ne_zero.mpr ht1) (by intro h; apply hc1; linear_combination h)) hz
  have hrn : r ≠ -1 := by
    intro h; rw [h,neg_one_mul] at hr
    have hz : (t+1)*(c-1)=0 := by linear_combination -hr
    exact (mul_ne_zero (by intro h; apply htb.2.2; linear_combination h) (sub_ne_zero.mpr hcpos)) hz
  have he : c+r=t*(1+r*c) := by linear_combination -hr
  have hd' : 1+r*c ≠ 0 := by
    intro h
    have hn : c+r=0 := by rw [he,h,mul_zero]
    have hz : (c-1)*(c+1)=0 := by linear_combination c*hn-h
    exact (mul_ne_zero (sub_ne_zero.mpr hcpos) (by intro h; apply hc1; linear_combination h)) hz
  have hn : c+r ≠ 0 := by rw [he]; exact mul_ne_zero ht0 hd'
  have hratio : (c+r)/(1+r*c)=t := (div_eq_iff hd').2 he
  exact ⟨r,hr0,hr1,hrn,hd',hn,by rw [hratio]; exact htn⟩

theorem weighted_injective (c r : K) (H : K→Prop)
    (hH : ∀ x, x≠0 → (H (-x) ↔ ¬H x))
    (ha : 1+r*c≠0) (hb : c+r≠0) (hn : ¬IsSquare ((c+r)/(1+r*c))) :
    Function.Injective (fun x=>P c H x+r*P c H (-x)) := by
  classical
  let t := (c+r)/(1+r*c)
  have ht : t≠0 := div_ne_zero hb ha
  have he (x : K) : P c H x+r*P c H (-x)=(1+r*c)*P t H x := by
    by_cases hx:x=0
    · simp [hx,Pzero]
    by_cases hh:H x
    · have hh' : ¬H (-x) := fun h=>(hH x hx).1 h hh
      simp [P,hh,hh']; ring
    · have hh' : H (-x) := (hH x hx).2 hh
      simp only [P,hh,hh', if_false,if_true,t,neg_sq]
      rw [← mul_assoc, mul_comm (1+r*c), div_mul_cancel₀ _ ha]
      ring
  intro x y h
  apply Pinj t H hn ht hH
  change P c H x+r*P c H (-x)=P c H y+r*P c H (-y) at h
  rw [he x,he y] at h
  exact mul_left_cancel₀ ha h

theorem exists_weighted (hchar : ringChar K ≠ 2) (hcard : 11 ≤ Fintype.card K) :
    ∃ (P : K→K) (r : K),
      r≠0 ∧ r≠1 ∧ r≠ -1 ∧ Function.Bijective P ∧ P 0=0 ∧ (∑ x,P x)=0 ∧
      (∀ x y,P x+P (-x)=P y+P (-y) ↔ x=y ∨ x= -y) ∧
      Function.Bijective (fun x=>P x+r*P (-x)) ∧
      Function.Bijective (fun x=>P x+r⁻¹*P (-x)) := by
  classical
  obtain ⟨c,hc0,hc1,hc⟩ := chooseC (K:=K) hchar (by omega)
  obtain ⟨H,hH⟩ := chooseHalf (K:=K) hchar
  obtain ⟨r,hr0,hr1,hrn,ha,hb,hn⟩ := ratio_choice hchar hcard c hc hc0 hc1
  have hi := Pinj c H hc hc0 hH
  have hbij : Function.Bijective (P c H) := ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have hwi := weighted_injective c r H hH ha hb hn
  have hri : Function.Injective (fun x=>P c H x+r⁻¹*P c H (-x)) := by
    intro x y h
    change P c H x+r⁻¹*P c H (-x)=P c H y+r⁻¹*P c H (-y) at h
    have he (x : K) : r*(P c H x+r⁻¹*P c H (-x)) = P c H (-x)+r*P c H (-(-x)) := by
      rw [neg_neg,mul_add,← mul_assoc,mul_inv_cancel₀ hr0,one_mul,add_comm]
    have hh : P c H (-x)+r*P c H (-(-x))=P c H (-y)+r*P c H (-(-y)) := by rw [← he x,← he y,h]
    exact neg_injective (hwi hh)
  refine ⟨P c H,r,hr0,hr1,hrn,hbij,Pzero c H,?_,fun x y=>(pairInj c H hc1 hH x y).2,
    ⟨hwi,Finite.injective_iff_surjective.mp hwi⟩,⟨hri,Finite.injective_iff_surjective.mp hri⟩⟩
  calc
    _ = ∑ x:K,x := (Equiv.ofBijective (P c H) hbij).sum_comp id
    _ = 0 := by simpa using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)

#print axioms ratio_choice
#print axioms weighted_injective
#print axioms exists_weighted
end CyclePilotWeightedReflection
