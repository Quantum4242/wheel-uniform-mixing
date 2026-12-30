import CyclePilotProjectionFull

open scoped BigOperators
namespace CyclePilotProjection
variable {N : ℕ} [NeZero N]

/-- Direct usable all-order relation theorem; the complete prime-divisor
list is obtained from Mathlib, with no supplied coverage premise. -/
theorem full_root_relation_preserved {A : Type*} [AddCommGroup A]
    (hN : 1 < N) (v : ZMod N → ℤ) (f : ZMod N → A)
    (hv : ∑ j, (v j : ℂ) * chi j = 0)
    (hf : ∀ p : ℕ, Nat.Prime p → p ∣ N → ∀ j,
      ∑ l : Fin p, f (j+(l:ℕ) • ((N/p:ℕ):ZMod N)) = 0) :
    ∑ j, v j • f j = 0 := by
  apply full_root_label_soundness N.primeFactorsList
    ((Nat.primeFactorsList_ne_nil N).mpr hN)
    (fun p => Nat.mem_primeFactorsList (NeZero.ne N)) v f
  · simpa [fourier] using hv
  · intro p hp
    exact hf p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)

#print axioms full_root_relation_preserved
end CyclePilotProjection

