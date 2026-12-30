import WheelSignedMean

noncomputable section
namespace WheelTwiceOddTransfer
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelOddFamilies WheelLabelLaw WheelOddReference CyclePilotCharacterWindow CyclePilotCorrelation WheelSectorCharacters WheelSignedMean
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {F C:Type} [Fintype F] [DecidableEq F] [AddCommGroup F] [Fintype C] [DecidableEq C] [AddCommGroup C]

/-- General twice-odd transfer: the charge coordinate distinguishes
the two signed sheets, while only same-sheet labels need separate
distinct eigenvalues. A strict size bound provides the Haar reserve. -/
theorem from_signed_labels {m:ℕ} [NeZero (2*m)] (hm:3≤m)
    (hF:1<Fintype.card F) (hsize:Fintype.card F<m-1)
    (hq:sound frequencies (qtag (n:=2*m)))
    (g:I (2*m)→F×C) (hg:sound frequencies g) (hg0:g (.inl ())=0)
    (hsep:∀ i j:ZMod (2*m),i≠0→j≠0→lam i≠lam j→
      i.val%2=j.val%2→(g (r i)).1≠(g (r j)).1)
    (hcharge:∀ i j:ZMod (2*m),i≠0→j≠0→((g (r i)).2=(g (r j)).2 ↔ i.val%2=j.val%2))
    (B:ℝ) (hB:0≤B) : lateLaw (2*m) B := by
  classical
  let v : AddChar F ℂ×AddChar C ℂ→ℝ := fun a=>catWeight false a.1/(Fintype.card C:ℝ)
  have hC : 0<(Fintype.card C:ℝ) := by exact_mod_cast Fintype.card_pos (α:=C)
  have hv (a:AddChar F ℂ×AddChar C ℂ) : 0≤v a := div_nonneg (cat_nonneg hF _ _) hC.le
  have hmass : ∑ a,v a=1 := by
    have h := signed_mean hF (0:F×C)
    simp only [Prod.fst_zero,Prod.snd_zero,if_true,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_sum] at h
    exact_mod_cast h
  let c : ℝ := -1/((Fintype.card F:ℝ)-1)
  have hpos : 0<(Fintype.card F:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hF)
  have hbound : (Fintype.card F:ℝ)+1<m := by exact_mod_cast (show Fintype.card F+1<m by omega)
  have hc : 2+((2*m:ℕ)-4:ℝ)*c<0 := by
    dsimp [c]
    have he : 2+((2*m:ℕ)-4:ℝ)*(-1/((Fintype.card F:ℝ)-1)) =
        (2*((Fintype.card F:ℝ)-1)-((2*m:ℕ)-4:ℝ))/((Fintype.card F:ℝ)-1) := by
      field_simp [hpos.ne']; ring
    rw [he]
    apply div_neg_of_neg_of_pos _ hpos
    push_cast
    linarith
  have hmom (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (hne:lam i≠lam j) :
      ∑ a,(v a:ℂ)*prodChar a.1 a.2 (g (r i)-g (r j)) = if i.val%2=j.val%2 then (c:ℂ) else 0 := by
    have h := signed_mean hF (g (r i)-g (r j))
    simp only [v,Complex.ofReal_div]
    rw [h]
    by_cases hp:i.val%2=j.val%2
    · have h2 : (g (r i)-g (r j)).2=0 := sub_eq_zero.mpr ((hcharge i j hi hj).mpr hp)
      have h1 : (g (r i)-g (r j)).1≠0 := sub_ne_zero.mpr (hsep i j hi hj hne hp)
      rw [if_pos h2,if_neg h1,if_pos hp]
      simp [c,Complex.ofReal_div,Complex.ofReal_sub]
    · have h2 : (g (r i)-g (r j)).2≠0 := sub_ne_zero.mpr (fun e=>hp ((hcharge i j hi hj).mp e))
      rw [if_neg h2,if_neg hp]
  exact WheelEvenCharacterTransfer.from_chars (m:=m) (F:=F×C) (A:=AddChar F ℂ×AddChar C ℂ) (by omega) hq g hg hg0 (fun a=>prodChar a.1 a.2) v hv hmass c hc hmom B hB
#print axioms from_signed_labels
end WheelTwiceOddTransfer
