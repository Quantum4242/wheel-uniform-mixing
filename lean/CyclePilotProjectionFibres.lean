import CyclePilotProjection

open scoped BigOperators
namespace CyclePilotProjection

theorem rectangle_exponent_lt {p q : ℕ} (b : Fin q × Fin p) :
    (b.1 : ℕ) + q*(b.2 : ℕ) < q*p := by
  calc
    _ < q*((b.2:ℕ)+1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt b.2.isLt)

/-- Actual division/remainder partition into p-element fibres of step q.
This uses only one axis at a time, not a simultaneous CRT partition. -/
noncomputable def fibreEquiv (p q : ℕ) [NeZero (q*p)] :
    Fin q × Fin p ≃ ZMod (q*p) :=
  Equiv.ofBijective (fun b => (((b.1 : ℕ) + q*(b.2 : ℕ) : ℕ) : ZMod (q*p))) (by
    have hq : 0 < q := by
      have hn := NeZero.ne (q*p)
      by_contra! h
      simp [show q=0 by omega] at hn
    constructor
    · intro a b hab
      have he : (a.1 : ℕ) + q*(a.2 : ℕ) = (b.1 : ℕ) + q*(b.2 : ℕ) := by
        have hh := congrArg ZMod.val hab
        simpa only [ZMod.val_natCast_of_lt (rectangle_exponent_lt a),
          ZMod.val_natCast_of_lt (rectangle_exponent_lt b)] using hh
      have hr := congrArg (fun i : ℕ => i % q) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.isLt,
        Nat.mod_eq_of_lt b.1.isLt] at hr
      have hdiv : (a.2 : ℕ) = b.2 := by
        have hh : q*(a.2:ℕ) = q*(b.2:ℕ) := by omega
        exact Nat.eq_of_mul_eq_mul_left hq hh
      exact Prod.ext (Fin.ext hr) (Fin.ext hdiv)
    · intro j
      let r : Fin q := ⟨j.val % q, Nat.mod_lt _ hq⟩
      let l : Fin p := ⟨j.val / q, (Nat.div_lt_iff_lt_mul hq).2
        (by simpa [Nat.mul_comm] using j.val_lt)⟩
      refine ⟨(r,l), ?_⟩
      change (((j.val%q + q*(j.val/q) : ℕ) : ZMod (q*p))) = j
      rw [Nat.mod_add_div, ZMod.natCast_zmod_val])

theorem fibreEquiv_apply (p q : ℕ) [NeZero (q*p)] (r : Fin q) (l : Fin p) :
    fibreEquiv p q (r,l) = (r:ℕ) + (l:ℕ) • (q : ZMod (q*p)) := by
  change (((r:ℕ)+q*(l:ℕ) : ℕ) : ZMod (q*p)) = _
  push_cast
  rw [nsmul_eq_mul]
  ring

theorem shift_fixed_iter {G : Type*} [Fintype G] [AddCommGroup G]
    (h : G) (v : G → ℤ) (hv : shift h v = v) (j : G) (l : ℕ) :
    v (j+l • h) = v j := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hh (x : G) : v (x+h)=v x := by
      have he := congrFun hv (x+h)
      simpa [shift] using he.symm
    rw [succ_nsmul, ← add_assoc, hh, ih]

/-- If integer coefficients are fixed by the cyclic fibre shift, their
pairing with arbitrary fibre-zero labels vanishes exactly, even in groups
with torsion. No multiplication by p is cancelled. -/
theorem cyclic_constant_fibres_pair_zero {p q : ℕ} [NeZero (q*p)]
    {A : Type*} [AddCommGroup A]
    (v : ZMod (q*p) → ℤ) (f : ZMod (q*p) → A)
    (hv : shift (q : ZMod (q*p)) v = v)
    (hf : ∀ j, ∑ l : Fin p, f (j+(l:ℕ) • (q : ZMod (q*p))) = 0) :
    pair v f = 0 := by
  apply constant_fibres_pair_zero (fibreEquiv p q) v f (fun r => v (r:ℕ))
  · intro r l
    rw [fibreEquiv_apply]
    exact shift_fixed_iter _ _ hv _ _
  · intro r
    simpa only [fibreEquiv_apply] using hf (r:ℕ)

#print axioms rectangle_exponent_lt
#print axioms fibreEquiv
#print axioms fibreEquiv_apply
#print axioms shift_fixed_iter
#print axioms cyclic_constant_fibres_pair_zero
end CyclePilotProjection

