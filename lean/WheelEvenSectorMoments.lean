import WheelEvenSeedLaw

noncomputable section
namespace WheelEvenSectorMoments
open scoped BigOperators
open Finset CyclePilotCorrelation CyclePilotEvenGapCount WheelEvenMoments
variable {m : ℕ} [NeZero (2*m)]

/-- Restore the two punctured terms of an arbitrary moment matrix.
The even-lag formula does not depend on any cross-sector moments. -/
theorem even_lag (M:ZMod (2*m)→ZMod (2*m)→ℂ) (c:ℝ)
    (heq:∀ i j,i≠0→j≠0→lam i=lam j→M i j=1)
    (hne:∀ i j,i≠0→j≠0→lam i≠lam j→i.val%2=j.val%2→M i j=(c:ℂ))
    (d:ZMod (2*m)) (hd:d≠0) (hp:d.val%2=0) :
    ∑ j,M (j+d) j = 2+((2*m:ℕ)-4:ℝ)*c+M d 0+M 0 (-d) := by
  classical
  let P : ZMod (2*m)→ZMod (2*m)→ℂ := fun i j=>if i=0∨j=0 then 0 else if i.val%2=j.val%2 then M i j else 0
  have hz1 (j:ZMod (2*m)) (_:j≠0) : P 0 j=0 := by simp [P]
  have hz2 (j:ZMod (2*m)) (_:j≠0) : P j 0=0 := by simp [P]
  have heq' (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i=lam j) : P i j=1 := by
    have he : i.val%2=j.val%2 := by
      by_contra hh
      have hh' : (i-j).val%2≠0 := by
        intro h0; apply hh
        simpa using (parity_preserved_iff j (i-j)).2 h0
      have h0 := equal_gaps_odd_shift (i-j) hh' j
      apply h0
      simpa using h
    simp [P,hi,hj,he,heq i j hi hj h]
  have hne' (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i≠lam j) :
      P i j=if i.val%2=j.val%2 then (c:ℂ) else 0 := by
    by_cases hp:i.val%2=j.val%2 <;> simp [P,hi,hj,hp,hne i j hi hj h]
  have hsum := punctured_parity P c 0 hz1 hz2 heq' hne' d hd
  rw [if_pos hp] at hsum
  have hh (j:ZMod (2*m)) : M (j+d) j=P (j+d) j+(if j=0 then M d 0 else 0)+(if j=-d then M 0 (-d) else 0) := by
    by_cases hj:j=0
    · subst j; simp [P,hd]
    by_cases hkd:j=-d
    · subst j; simp [P,hd]
    have h0:j+d≠0 := fun h=>hkd (eq_neg_of_add_eq_zero_left h)
    simp [P,h0,hj,hkd,(parity_preserved_iff j d).mpr hp]
  simp_rw [hh,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,if_true,hsum]

/-- Odd-lag accounting with two zero modes in the same parity sector.
The sum uses just four indicator sums; the exceptional zero-mode
lag automatically changes two coefficients. -/
theorem odd_lag (M:ZMod (2*m)→ZMod (2*m)→ℂ) (c e:ℂ) (a:ZMod (2*m))
    (ha:a≠0) (han:a≠-a) (hap:a.val%2=(-a).val%2)
    (hcross:∀ i j,i≠0→j≠0→i.val%2≠j.val%2→
      M i j=if i=a∨i= -a∨j=a∨j= -a then c else e)
    (d:ZMod (2*m)) (hd:d≠0) (hp:d.val%2≠0) :
    ∑ j,M (j+d) j = (if d=a∨d= -a then 2*c+((2*m:ℕ)-4:ℝ)*e else 4*c+((2*m:ℕ)-6:ℝ)*e)
       +M d 0+M 0 (-d) := by
  classical
  let Q : ZMod (2*m)→ℂ := fun j => (if j=a then c-e else 0)+(if j= -a then c-e else 0)
  have hQ0 : Q 0=0 := by simp [Q,Ne.symm ha,Ne.symm (neg_ne_zero.mpr ha)]
  have hQneg : Q (-d)=Q d := by
    simp only [Q,neg_eq_iff_eq_neg,neg_neg]
    ac_rfl
  have hQd : Q d=if d=a∨d= -a then c-e else 0 := by
    by_cases h1:d=a
    · subst d; simp [Q,han]
    · by_cases h2:d= -a <;> simp [Q,h1,h2,Ne.symm han]
  have hQr : ∑ j:ZMod (2*m),Q j=2*(c-e) := by
    simp [Q,sum_add_distrib]; ring
  have hshift : ∑ j:ZMod (2*m),Q (j+d)=∑ j:ZMod (2*m),Q j := Equiv.sum_comp (Equiv.addRight d) Q
  have hh (j:ZMod (2*m)) : M (j+d) j = e+Q (j+d)+Q j+
      (if j=0 then M d 0-e-Q d else 0)+
      (if j= -d then M 0 (-d)-e-Q d else 0) := by
    by_cases hj:j=0
    · subst j; simp [hQ0,hd] <;> ring
    by_cases hkd:j= -d
    · subst j; simp [hQ0,hQneg,hd] <;> ring
    have h0:j+d≠0 := fun h=>hkd (eq_neg_of_add_eq_zero_left h)
    have hpar:(j+d).val%2≠j.val%2 := fun h=>hp ((parity_preserved_iff j d).mp h)
    rw [hcross _ _ h0 hj hpar]
    simp only [hj,hkd,if_false,add_zero,Q]
    have hx : ¬((j+d=a∨j+d= -a)∧(j=a∨j= -a)) := by
      rintro ⟨h1,h2⟩
      apply hpar
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> simp [hap]
    by_cases h1:j+d=a
    · have h2:j+d≠ -a := fun h=>han (h1.symm.trans h)
      have h3:j≠a := fun h=>hx ⟨Or.inl h1,Or.inl h⟩
      have h4:j≠ -a := fun h=>hx ⟨Or.inl h1,Or.inr h⟩
      simp [h1,h2,h3,h4,han] <;> ring
    · by_cases h2:j+d= -a
      · have h3:j≠a := fun h=>hx ⟨Or.inr h2,Or.inl h⟩
        have h4:j≠ -a := fun h=>hx ⟨Or.inr h2,Or.inr h⟩
        simp [h1,h2,h3,h4,Ne.symm han] <;> ring
      · by_cases h3:j=a
        · have h4:j≠ -a := fun h=>han (h3.symm.trans h)
          rw [if_pos (Or.inr (Or.inr (Or.inl h3))),if_neg h1,if_neg h2,if_pos h3,if_neg h4]
          ring
        · by_cases h4:j= -a
          · rw [if_pos (Or.inr (Or.inr (Or.inr h4))),if_neg h1,if_neg h2,if_neg h3,if_pos h4]
            ring
          · simp [h1,h2,h3,h4]
  simp_rw [hh,sum_add_distrib]
  rw [hshift,hQr]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true,hQd]
  by_cases h:d=a∨d= -a <;> simp [h] <;> push_cast <;> ring

#print axioms even_lag
#print axioms odd_lag
end WheelEvenSectorMoments
