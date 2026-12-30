import CyclePilotDoubleOddSpectrum

/-! Exact equal-gap counts for every even cycle. -/
noncomputable section
namespace CyclePilotEvenGapCount
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount CyclePilotDoubleOddSpectrum
variable {m : ℕ} [NeZero (2*m)]

theorem val_reflection_equation (x d : ZMod (2*m)) :
    x+d = -x ↔ (2*x.val+d.val) % (2*m) = 0 := by
  calc
    x+d = -x ↔ (2:ZMod (2*m))*x+d = 0 := by
      constructor <;> intro he <;> linear_combination he
    _ ↔ ((2*x.val+d.val : ℕ) : ZMod (2*m)) = 0 := by
      simp [Nat.cast_add, Nat.cast_mul]
    _ ↔ (2*x.val+d.val) % (2*m) = 0 := by
      rw [← ZMod.val_natCast (2*m)]
      constructor
      · intro he; simp [he]
      · intro he
        rw [← ZMod.natCast_zmod_val ((2*x.val+d.val : ℕ) : ZMod (2*m)), he]
        simp

theorem parity_preserved_iff (x d : ZMod (2*m)) :
    (x+d).val % 2 = x.val % 2 ↔ d.val % 2 = 0 := by
  rw [ZMod.val_add]
  have h := Nat.mod_add_div (x.val+d.val) (2*m)
  rw [show 2*m*((x.val+d.val)/(2*m))=2*(m*((x.val+d.val)/(2*m))) by ring] at h
  omega

theorem equal_gaps_odd_shift (d : ZMod (2*m)) (hd : d.val % 2 ≠ 0)
    (x : ZMod (2*m)) : lam (x+d) ≠ lam x := by
  intro h
  rcases (lam_eq_iff _ _).mp h with he|he
  · have hz : d=0 := by linear_combination he
    simp [hz] at hd
  · have hz := (val_reflection_equation x d).mp he
    have hm := Nat.mod_add_div (2*x.val+d.val) (2*m)
    rw [show 2*m*((2*x.val+d.val)/(2*m))=2*(m*((2*x.val+d.val)/(2*m))) by ring] at hm
    omega

theorem equal_gaps_even_shift (d : ZMod (2*m)) (hd : d ≠ 0)
    (he : d.val % 2 = 0) (x : ZMod (2*m)) :
    lam (x+d) = lam x ↔
      x.val = m-d.val/2 ∨ x.val = 2*m-d.val/2 := by
  have hxd := ZMod.val_lt x
  have hdd := ZMod.val_lt d
  have hdz : 0 < d.val := by
    by_contra! h
    apply hd
    rw [← ZMod.natCast_zmod_val d, Nat.eq_zero_of_le_zero h]
    simp
  rw [lam_eq_iff]
  have hne : x+d ≠ x := by
    intro hx; exact hd (by linear_combination hx)
  rw [or_iff_right hne, val_reflection_equation]
  constructor
  · intro hz
    let q := (2*x.val+d.val)/(2*m)
    have hq : q < 3 := by
      dsimp [q]
      apply (Nat.div_lt_iff_lt_mul (NeZero.pos (2*m))).2
      omega
    have h := Nat.mod_add_div (2*x.val+d.val) (2*m)
    rw [hz, zero_add] at h
    change 2*m*q = 2*x.val+d.val at h
    interval_cases q <;> omega
  · rintro (hx|hx) <;> rw [hx]
    · have hh : 2*(m-d.val/2)+d.val=2*m := by omega
      rw [hh, Nat.mod_self]
    · have hh : 2*(2*m-d.val/2)+d.val=2*(2*m) := by omega
      rw [hh, Nat.mul_comm 2 (2*m), Nat.mul_mod_right]

/-- Same-parity constant nonzero moments and zero cross-parity
moments give the required raw correlation value. -/
theorem parity_target_sum (d : ZMod (2*m)) (hd : d ≠ 0) (C v : ℝ) :
    (∑ x : ZMod (2*m), if lam (x+d) = lam x then C
       else if (x+d).val % 2 = x.val % 2 then v else 0) =
      if d.val % 2 = 0 then 2*C+((2*m : ℕ)-2 : ℝ)*v else 0 := by
  classical
  by_cases he : d.val % 2 = 0
  · rw [if_pos he]
    have hdz : 0 < d.val := by
      by_contra! h
      apply hd
      rw [← ZMod.natCast_zmod_val d, Nat.eq_zero_of_le_zero h]
      simp
    have hdd := ZMod.val_lt d
    let a : ZMod (2*m) := (m-d.val/2 : ℕ)
    let b : ZMod (2*m) := (2*m-d.val/2 : ℕ)
    have ha : a.val = m-d.val/2 := ZMod.val_natCast_of_lt (by omega)
    have hb : b.val = 2*m-d.val/2 := ZMod.val_natCast_of_lt (by omega)
    have hab : a ≠ b := by
      intro hh
      rw [hh, hb] at ha
      omega
    have ht (x : ZMod (2*m)) :
        (if lam (x+d) = lam x then C
         else if (x+d).val % 2 = x.val % 2 then v else 0) =
          v+(if x=a then C-v else 0)+(if x=b then C-v else 0) := by
      have hval (y : ZMod (2*m)) : x.val=y.val ↔ x=y :=
        ⟨fun h => ZMod.val_injective _ h, fun h => congrArg ZMod.val h⟩
      have hh : lam (x+d) = lam x ↔ x=a ∨ x=b := by
        rw [equal_gaps_even_shift d hd he x, ← ha, ← hb, hval, hval]
      simp only [(parity_preserved_iff x d).2 he, if_true, hh]
      by_cases hxa : x=a
      · have hxb : x≠b := by simpa [hxa] using hab
        simp [hxa,hxb,hab,Ne.symm hab] <;> ring
      · by_cases hxb : x=b <;> simp [hxa,hxb,hab,Ne.symm hab] <;> ring
    simp_rw [ht, sum_add_distrib]
    simp [ZMod.card]
    ring
  · rw [if_neg he]
    apply sum_eq_zero
    intro x hx
    rw [if_neg (equal_gaps_odd_shift d he x), if_neg (fun h => he ((parity_preserved_iff x d).1 h))]

#print axioms parity_target_sum
#print axioms val_reflection_equation
#print axioms parity_preserved_iff
#print axioms equal_gaps_odd_shift
#print axioms equal_gaps_even_shift
end CyclePilotEvenGapCount
