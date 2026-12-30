import CyclePilotCorePackedHistogram

namespace CyclePilotCorePacked
open Finset CyclePilotProjection CyclePilotAxis CyclePilotPackedOdd
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- Reindex a complete top fibre after moving its starting point by any
integer multiple of the fibre step. Only N/p representatives need checking. -/
theorem fibre_sum_from_period {A : Type*} [AddCommMonoid A] (p q : ℕ)
    [NeZero p] [NeZero (q*p)] (t : ZMod (q*p)→A)
    (h : ∀ r : Fin q,∑ l : Fin p,t ((r:ℕ)+(l:ℕ) • (q:ZMod (q*p)))=0)
    (j : ZMod (q*p)) :
    ∑ l : Fin p,t (j+(l:ℕ) • (q:ZMod (q*p)))=0 := by
  obtain ⟨⟨r,k⟩,rfl⟩ := (fibreEquiv p q).surjective j
  rw [fibreEquiv_apply]
  let e : Fin p ≃ Fin p := (finResidue p).trans
    ((Equiv.addLeft (finResidue p k)).trans (finResidue p).symm)
  have he (l : Fin p) : (e l:ℕ) ≡ (k:ℕ)+(l:ℕ) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← finResidue_apply p (e l)]
    change (finResidue p) ((finResidue p).symm (finResidue p k+finResidue p l))=_
    rw [Equiv.apply_symm_apply,finResidue_apply,finResidue_apply,Nat.cast_add]
  have he' (l : Fin p) :
      (e l:ℕ) • (q:ZMod (q*p)) = (k:ℕ) • (q:ZMod (q*p))+(l:ℕ) • (q:ZMod (q*p)) := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((he l).mul_left' q)
    push_cast at hh
    simp only [nsmul_eq_mul]
    linear_combination hh
  calc
    _ = ∑ l : Fin p,t ((r:ℕ)+(e l:ℕ) • (q:ZMod (q*p))) := by
      apply sum_congr rfl
      intro l hl
      rw [he',add_assoc]
    _ = ∑ l : Fin p,t ((r:ℕ)+(l:ℕ) • (q:ZMod (q*p))) :=
      e.sum_comp (fun l : Fin p=>t ((r:ℕ)+(l:ℕ) • (q:ZMod (q*p))))
    _ = 0 := h r

theorem fibre_single_raw (width data p : ℕ) (j : ZMod N)
    (hraw : rawFibre N Q width data p j.val%Q=0) :
    ∑ l : Fin p,label (M:=Q) width data (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  have he (l : Fin p) : label (M:=Q) width data (j+(l:ℕ) • ((N/p:ℕ):ZMod N)) =
      (digit N Q width data ((j.val+l.val*(N/p))%N):ZMod Q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (label (M:=Q) width data _),packed_val]
    rw [nsmul_eq_mul,← Nat.cast_mul,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
  simp_rw [he]
  rw [← Nat.cast_sum,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ=>digit N Q width data ((j.val+l*(N/p))%N)) p,← lsum_eq_range]
  exact hraw

theorem fibre_from_period_raw (width data p : ℕ) (hp : 0<p) (hd : p∣N)
    (hraw : ∀ r : Fin (N/p),rawFibre N Q width data p r.val%Q=0)
    (j : ZMod N) :
    ∑ l : Fin p,label (M:=Q) width data (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  obtain ⟨q,hq⟩ := hd
  have hN : N=q*p := hq.trans (Nat.mul_comm p q)
  clear hq
  subst N
  have hdiv : q*p/p=q := Nat.mul_div_cancel q hp
  letI : NeZero p := ⟨hp.ne'⟩
  rw [hdiv]
  apply fibre_sum_from_period p q (label width data)
  intro r
  have hr : r.val<q*p := lt_of_lt_of_le r.isLt (by nlinarith : q≤q*p)
  have hval : ((r:ℕ):ZMod (q*p)).val=r.val := ZMod.val_natCast_of_lt hr
  have hrw : rawFibre (q*p) Q width data p ((r:ℕ):ZMod (q*p)).val%Q=0 := by
    rw [hval]
    exact hraw ⟨r.val,by simpa only [hdiv] using r.isLt⟩
  simpa only [hdiv] using fibre_single_raw width data p ((r:ℕ):ZMod (q*p)) hrw

#print axioms fibre_sum_from_period
#print axioms fibre_single_raw
#print axioms fibre_from_period_raw
end CyclePilotCorePacked
