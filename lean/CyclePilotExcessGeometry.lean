import CyclePilotResidueBlock
import CyclePilotOddGapCount

/-! Residue-block moments for arbitrary odd excess. The three excluded
low fibres (central input, central output, reflected pair) have exactly
N points each. This avoids dependence on a random-permutation argument. -/
noncomputable section
namespace CyclePilotExcessGeometry
open scoped BigOperators
open Finset CyclePilotResidueBlock CyclePilotAxis CyclePilotOddGapCount
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]

def low : ZMod (M*N) →+ ZMod M :=
  (ZMod.castHom (dvd_mul_right M N) (ZMod M)).toAddMonoidHom

theorem low_block (r : Fin M) (a : ZMod N) :
    low (blockEquiv M N (r,a))=(r.val:ZMod M) := by
  rw [blockEquiv_apply]
  change (ZMod.castHom (dvd_mul_right M N) (ZMod M)) ((r.val:ZMod (M*N))+embed a)=_
  unfold embed
  rw [map_add,map_natCast,map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

theorem low_embed (a : ZMod N) : low (M:=M) (embed a)=0 := by
  let r : Fin M := ⟨0,NeZero.pos M⟩
  have hh := blockEquiv_apply r a
  simp [r] at hh
  rw [←hh,low_block]
  simp [r]

theorem low_fibre (a : ZMod M) (c : ℂ) :
    ∑ j : ZMod (M*N), (if low j=a then c else 0)=N*c := by
  classical
  rw [← Equiv.sum_comp (blockEquiv M N)]
  simp_rw [Fintype.sum_prod_type,low_block]
  rw [Finset.sum_eq_single ((finResidue M).symm a)]
  · simp [← finResidue_apply]
  · intro r _ hr
    have hne : (r.val:ZMod M)≠a := by
      rw [← finResidue_apply,← (finResidue M).apply_symm_apply a]
      exact fun he=>hr ((finResidue M).injective he)
    simp [hne]
  · simp

theorem low_zero_iff (x : ZMod (M*N)) :
    low x=0 ↔ ∃ a : ZMod N,x=embed a := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [low_block]
  constructor
  · intro h
    have hr := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt r.isLt,ZMod.val_zero] at hr
    refine ⟨a,?_⟩
    rw [blockEquiv_apply,hr,Nat.cast_zero,zero_add]
  · rintro ⟨b,hb⟩
    have hh := congrArg (low (M:=M)) hb
    rwa [low_block,low_embed] at hh

/-- A unique midpoint in each odd cyclic group. -/
theorem midpoint (ho : Odd N) (h : ZMod N) (hh : h≠0) :
    ∃! k : ZMod N,k+h= -k := by
  obtain ⟨k,hk,hu⟩ := unique_equal_gap ho h hh
  have he : k+h= -k := by
    rcases (lam_eq_iff _ _).mp hk with he|he
    · exact False.elim (hh (by linear_combination he))
    · exact he
  exact ⟨k,he,fun j hj=>hu j ((lam_eq_iff _ _).mpr (Or.inr hj))⟩

theorem midpoint_sum (ho : Odd N) (h : ZMod N) (hh : h≠0) :
    ∑ j : ZMod N, (if j+h= -j then (1:ℂ) else 0)=1 := by
  classical
  obtain ⟨k,hk,hu⟩ := midpoint ho h hh
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j _ hj
    exact if_neg (fun he=>hj (hu j he))
  · simp

/-- The number of pairs joining two distinct noncentral representative
blocks at a long displacement is exactly (M-3)*N. -/
theorem long_other_sum (ho : Odd M) (h : ZMod (M*N)) (hh : low h≠0) (c : ℂ) :
    ∑ j : ZMod (M*N),
      (if low j≠0 ∧ low (j+h)≠0 ∧ low (j+h)≠ -low j then c else 0) =
      ((M:ℂ)-3)*N*c := by
  classical
  let d := low h
  obtain ⟨k,hk,hu⟩ := midpoint ho d hh
  have hk0 : k≠0 := by intro hz; subst k; simp [d,hh] at hk
  have hk1 : k≠ -d := by intro he; rw [he,neg_add_cancel,neg_neg] at hk; exact hh hk.symm
  have d0 : -d≠0 := neg_ne_zero.mpr hh
  have he (r : ZMod M) :
      (if r≠0 ∧ r+d≠0 ∧ r+d≠ -r then c else 0) =
        c-(if r=0 then c else 0)-(if r= -d then c else 0)-(if r=k then c else 0) := by
    have he1 : r+d=0 ↔ r= -d := by constructor <;> intro h <;> linear_combination h
    have he2 : r+d= -r ↔ r=k := ⟨hu r,fun h=>h.symm ▸ hk⟩
    by_cases h0:r=0
    · have h1 : r≠ -d := fun he=>d0 (he.symm.trans h0)
      have h2 : r≠k := fun he=>hk0 (he.symm.trans h0)
      simp [h0,h1,h2,hh,d,hk0,Ne.symm hk0]
    · by_cases h1:r= -d
      · have h2 : r≠k := fun he=>hk1 (he.symm.trans h1)
        have hz : r+d=0 := he1.mpr h1
        simp [h0,h1,h2,hz,hh,d,hk1,Ne.symm hk1]
      · by_cases h2:r=k
        · have heq : r+d= -r := he2.mpr h2
          simp [h0,h1,h2,heq,hk0,hk1,hk]
        · have hn1 : r+d≠0 := fun he=>h1 (he1.mp he)
          have hn2 : r+d≠ -r := fun he=>h2 (he2.mp he)
          simp [h0,h1,h2,hn1,hn2]
  simp only [map_add]
  change (∑ j : ZMod (M*N), if low j≠0 ∧ low j+d≠0 ∧ low j+d≠ -low j then c else 0)=_
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,low_fibre,low_fibre,low_fibre]
  simp [ZMod.card]
  push_cast
  ring

theorem long_reflect_sum (ho : Odd (M*N)) (h : ZMod (M*N)) (hh : low h≠0) :
    ∑ j : ZMod (M*N), (if j+h= -j then (1:ℂ) else 0)=1 :=
  midpoint_sum ho h (fun he=>hh (he ▸ map_zero low))

/-- A generic long-displacement readout for the excess pool. The central
and other same-block terms vanish unless they are the unique actual
reflection match. -/
theorem long_sum (hoM : Odd M) (hoN : Odd N) (h : ZMod (M*N)) (hh : low h≠0) (c : ℂ) :
    ∑ j : ZMod (M*N),
      ((if j+h= -j then (1:ℂ) else 0) +
       (if low j≠0 ∧ low (j+h)≠0 ∧ low (j+h)≠ -low j then c else 0)) =
      1+((M:ℂ)-3)*N*c := by
  rw [sum_add_distrib,long_reflect_sum (hoM.mul hoN) h hh,long_other_sum hoM h hh]

/-- For a pure high displacement the central block contributes the
base ordinary row, and all noncentral diagonal matches are impossible. -/
theorem short_sum (d : ZMod N) (F : ZMod N→ℂ) :
    (∑ j : ZMod (M*N), if low j=0 then F ((blockEquiv M N).symm j).2 else 0) =
      ∑ a : ZMod N,F a := by
  classical
  rw [← Equiv.sum_comp (blockEquiv M N)]
  simp_rw [Fintype.sum_prod_type,low_block,Equiv.symm_apply_apply]
  let r : Fin M := ⟨0,NeZero.pos M⟩
  rw [Finset.sum_eq_single r]
  · simp [r]
  · intro s _ hs
    have hne : (s.val:ZMod M)≠0 := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt s.isLt,ZMod.val_zero] at hh
      exact hs (Fin.ext hh)
    simp [hne]
  · simp

#print axioms low_block
#print axioms low_fibre
#print axioms low_zero_iff
#print axioms long_other_sum
#print axioms long_sum
#print axioms short_sum
end CyclePilotExcessGeometry
