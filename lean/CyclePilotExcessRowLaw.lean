import CyclePilotExcessPairLaw

/-! Exact physical rows of the finite excess pool. Short shifts remain
the prescribed central margin; every long shift has the same independently
adjustable return. -/
noncomputable section
namespace CyclePilotExcessGeometry
open scoped BigOperators ComplexConjugate
open Finset CyclePilotResidueBlock CyclePilotExcessPool CyclePilotCoreFiniteRetarget
open CyclePilotCoreRowLaw
variable {M N b : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {I J : Type} [Fintype I] [Fintype J] {δ γ : ℝ}
variable (L : FiniteMarginLaw N I δ ∅) (P : Translated N (Fin b) J (γ:ℂ))
variable (hb : 0<b) (hM : M=2*b+1)

theorem high_embed (a : ZMod N) : high (M:=M) (b:=b) (embed a)=a := by
  let r : Fin M:=⟨0,NeZero.pos M⟩
  have hh := blockEquiv_apply r a
  simp [r] at hh
  unfold high
  rw [←hh,canonPair_block]
  simp [canonBlock]

theorem central_high_add (x : ZMod (M*N)) (hx : low x=0) (d : ZMod N) :
    high (b:=b) (x+embed d)=high (b:=b) x+d := by
  obtain ⟨a,rfl⟩ := (low_zero_iff x).mp hx
  rw [←embed_add,high_embed,high_embed]

theorem central_high_raw (x : ZMod (M*N)) (hx : low x=0) :
    high (b:=b) x=((blockEquiv M N).symm x).2 := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [low_block] at hx
  have hr:=congrArg ZMod.val hx
  rw [ZMod.val_natCast_of_lt r.isLt,ZMod.val_zero] at hr
  simp [high,canonPair_block,canonBlock,hr]

omit [NeZero M] in
theorem two_torsion (ho : Odd M) (x : ZMod M) (hx : x= -x) : x=0 := by
  have hunit := (ZMod.isUnit_iff_coprime 2 M).mpr ho.coprime_two_left
  have hh : (2:ZMod M)*x=0 := by linear_combination hx
  exact hunit.mul_left_cancel (by simpa using hh)

include hM in
theorem short_difference (hoM : Odd M) (h : ZMod (M*N)) (hn : h≠0) (hh : low h=0) :
    ∑ a : I×J,(weight L P a:ℂ)*∑ x,(phase L P hb a (x+h):ℂ)*conj (phase L P hb a x:ℂ)=-(δ:ℂ) := by
  classical
  obtain ⟨d,rfl⟩ := (low_zero_iff h).mp hh
  have hd : d≠0 := fun he=>hn (by rw [he,embed_zero])
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [pair_difference L P hb hM]
  have hpoint (x : ZMod (M*N)) :
      (if low (x+embed d)=0 ∧ low x=0 then
          ∑ i,(L.weight i:ℂ)*(L.phase i (high (b:=b) (x+embed d)):ℂ)*conj (L.phase i (high (b:=b) x):ℂ)
        else if low (x+embed d)=0 ∨ low x=0 then 0
        else if blockID hb (x+embed d)=blockID hb x then
          (if x+embed d=x ∨ x+embed d= -x then 1 else 0)
        else (γ:ℂ)/(N:ℂ)) =
       if low x=0 then
         ∑ i,(L.weight i:ℂ)*(L.phase i (((blockEquiv M N).symm x).2+d):ℂ)*
           conj (L.phase i ((blockEquiv M N).symm x).2:ℂ)
       else 0 := by
    have he : low (x+embed d)=low x := by rw [map_add,low_embed,add_zero]
    by_cases hx:low x=0
    · simp [he,hx,central_high_add x hx d,central_high_raw x hx]
    · have hID := (blockID_eq hb hM (x:=x+embed d) (fun e=>hx (he.symm.trans e)) hx).mpr (Or.inl he)
      have hn1 : x+embed d≠x := by intro e; exact hn (by linear_combination e)
      have hn2 : x+embed d≠ -x := by
        intro e
        exact hx (two_torsion hoM _ (he.symm.trans ((congrArg low e).trans (map_neg low x))))
      simp [he,hx,hID,hn1,hn2]
  simp_rw [hpoint]
  rw [short_sum (M:=M) d (fun a=>∑ i,(L.weight i:ℂ)*(L.phase i (a+d):ℂ)*conj (L.phase i a:ℂ))]
  rw [sum_comm]
  simp_rw [mul_assoc,←mul_sum]
  exact L.difference d hd

include hM in
theorem long_difference (hoM : Odd M) (hoN : Odd N) (h : ZMod (M*N)) (hh : low h≠0) :
    ∑ a : I×J,(weight L P a:ℂ)*∑ x,(phase L P hb a (x+h):ℂ)*conj (phase L P hb a x:ℂ)=
      (1+((M:ℝ)-3)*γ:ℝ) := by
  classical
  have hn : h≠0 := fun e=>hh (e ▸ map_zero low)
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [pair_difference L P hb hM]
  have hpoint (x : ZMod (M*N)) :
      (if low (x+h)=0 ∧ low x=0 then
          ∑ i,(L.weight i:ℂ)*(L.phase i (high (b:=b) (x+h)):ℂ)*conj (L.phase i (high (b:=b) x):ℂ)
        else if low (x+h)=0 ∨ low x=0 then 0
        else if blockID hb (x+h)=blockID hb x then (if x+h=x ∨ x+h= -x then 1 else 0)
        else (γ:ℂ)/(N:ℂ)) =
      (if x+h= -x then 1 else 0) +
      (if low x≠0 ∧ low (x+h)≠0 ∧ low (x+h)≠ -low x then (γ:ℂ)/(N:ℂ) else 0) := by
    have hsame : low (x+h)≠low x := by rw [map_add]; intro e; exact hh (by linear_combination e)
    have hn1 : x+h≠x := fun e=>hn (by linear_combination e)
    have hneg : x+h= -x → low (x+h)= -low x := fun e=>(congrArg low e).trans (map_neg low x)
    by_cases hx:low x=0 <;> by_cases hy:low (x+h)=0
    · exact False.elim (hsame (hy.trans hx.symm))
    · have hre : x+h≠ -x := fun he=>hy (by simpa [hx] using hneg he)
      simp [hx,hy,hre,-map_add]
    · have hre : x+h≠ -x := fun he=>hx (by simpa [hy] using hneg he)
      simp [hx,hy,hre,-map_add]
    · have hID : blockID hb (x+h)=blockID hb x ↔ low (x+h)= -low x := by
        rw [blockID_eq hb hM hy hx]; exact or_iff_right hsame
      by_cases he : low (x+h)= -low x
      · simp [hx,hID.mpr he,he,hn,-map_add]
      · have hre : x+h≠ -x := fun e=>he (hneg e)
        simp [hx,hy,mt hID.mp he,he,hre,-map_add]
  simp_rw [hpoint]
  rw [long_sum hoM hoN h hh]
  push_cast
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem anomalous_row (h : ZMod (M*N)) :
    ∑ a : I×J,(weight L P a:ℂ)*∑ x,(phase L P hb a (x+h):ℂ)*(phase L P hb a x:ℂ)=0 := by
  classical
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  simp_rw [pair_anomalous L P hb]
  by_cases hh:low h=0
  · obtain ⟨d,rfl⟩ := (low_zero_iff h).mp hh
    have hx (x : ZMod (M*N)) : low (x+embed d)=low x := by rw [map_add,low_embed,add_zero]
    have hp (x : ZMod (M*N)) :
        (if low (x+embed d)=0 ∧ low x=0 then
          ∑ i,(L.weight i:ℂ)*(L.phase i (high (b:=b) (x+embed d)):ℂ)*(L.phase i (high (b:=b) x):ℂ)
        else 0) =
        if low x=0 then
          ∑ i,(L.weight i:ℂ)*(L.phase i (((blockEquiv M N).symm x).2+d):ℂ)*
            (L.phase i ((blockEquiv M N).symm x).2:ℂ)
        else 0 := by
      by_cases he:low x=0
      · simp [hx,he,central_high_add x he d,central_high_raw x he]
      · simp [hx,he]
    simp_rw [hp]
    rw [short_sum (M:=M) d (fun a=>∑ i,(L.weight i:ℂ)*(L.phase i (a+d):ℂ)*(L.phase i a:ℂ)),sum_comm]
    simp_rw [mul_assoc,←mul_sum]
    exact L.anomalous d
  · apply sum_eq_zero
    intro x _
    have hn : ¬(low (x+h)=0 ∧ low x=0) := by intro he; apply hh; simpa [map_add,he.2] using he.1
    exact ite_eq_right hn

include hM in
def rowLaw (hN : 1<N) (hoN : Odd N) (hcover : ∀ p : ℕ,p.Prime→p∣M*N→p∣N) :
    RowLaw (M*N) (I×J) (fun h=>if low h=0 then -δ else 1+((M:ℝ)-3)*γ) ∅ where
  weight:=weight L P
  phase:=phase L P hb
  nonneg:=weight_nonneg L P
  mass:=weight_mass L P
  legal:=phase_legal L P hb hM hN hoN hcover
  reflect:=phase_reflect L P hb hM
  difference:=by
    intro h hn
    by_cases hh:low h=0
    · simpa [hh] using short_difference L P hb hM ⟨b,by omega⟩ h hn hh
    · simpa [hh] using long_difference L P hb hM ⟨b,by omega⟩ hoN h hh
  anomalous:=anomalous_row L P hb
  distinguished:=by simp

#print axioms short_difference
#print axioms long_difference
#print axioms anomalous_row
#print axioms rowLaw
end CyclePilotExcessGeometry
