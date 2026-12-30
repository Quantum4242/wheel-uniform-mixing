import CyclePilotProjection

open scoped BigOperators Matrix
noncomputable section
namespace CyclePilotProjection
open Finset
open AddChar
variable {N : ℕ} [NeZero N]

abbrev chi (a : ZMod N) : ℂ := CyclePilotFourier.χ a

def fourier (v : ZMod N → ℤ) (k : ZMod N) : ℂ :=
  ∑ j, (v j : ℂ) * chi (k*j)

theorem fourier_pair (v : ZMod N → ℤ) (k : ZMod N) :
    fourier v k = pair v (fun j => chi (k*j)) := by
  simp [fourier, pair, zsmul_eq_mul]

theorem fourier_injective : Function.Injective (fourier (N := N)) := by
  intro v w hvw
  have hmul : CyclePilotFourier.F *ᵥ (fun j => (v j : ℂ)) =
      CyclePilotFourier.F *ᵥ (fun j => (w j : ℂ)) := by
    funext k
    simpa [fourier, CyclePilotFourier.F, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hvw k
  have h := congrArg (fun x => CyclePilotFourier.G *ᵥ x) hmul
  rw [Matrix.mulVec_mulVec, CyclePilotFourier.GF, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, CyclePilotFourier.GF, Matrix.one_mulVec] at h
  funext j
  exact_mod_cast congrFun h j

theorem fourier_shift (h : ZMod N) (v : ZMod N → ℤ) (k : ZMod N) :
    fourier (shift h v) k = chi (k*h) * fourier v k := by
  rw [fourier_pair, shift_pair, fourier]
  simp_rw [mul_add, map_add_eq_mul, zsmul_eq_mul]
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

def multiplier (p : ℕ) (h k : ZMod N) : ℂ :=
  (p : ℂ) - ∑ l : Fin p, chi (k*((l:ℕ) • h))

theorem fourier_cut (p : ℕ) (h : ZMod N) (v : ZMod N → ℤ) (k : ZMod N) :
    fourier (cut p h v) k = multiplier p h k * fourier v k := by
  unfold fourier cut fibreSum multiplier
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    change fourier (shift ((l:ℕ) • h) v) k = _
    exact fourier_shift _ _ _

theorem fourier_projection (ps : List (ℕ × ZMod N)) (v : ZMod N → ℤ) (k : ZMod N) :
    fourier (projection ps v) k =
      (ps.map (fun a => multiplier a.1 a.2 k)).prod * fourier v k := by
  induction ps with
  | nil => simp [projection]
  | cons a ps ih =>
    rcases a with ⟨p,h⟩
    simp only [projection, fourier_cut, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem multiplier_zero_of_phase_one (p : ℕ) (h k : ZMod N)
    (hk : chi (k*h) = 1) : multiplier p h k = 0 := by
  unfold multiplier
  have hl (l : Fin p) : chi (k*((l:ℕ) • h)) = 1 := by
    have he : k*((l:ℕ) • h) = (l:ℕ) • (k*h) := by
      simp only [nsmul_eq_mul]
      ring
    rw [he]
    change ZMod.stdAddChar ((l:ℕ) • (k*h)) = 1
    rw [AddChar.map_nsmul_eq_pow]
    change chi (k*h) ^ (l:ℕ) = 1
    rw [hk, one_pow]
  simp_rw [hl]
  simp

/-- Fourier proof of the prime-excluded projection invariance once each
frequency is shown to vanish through the appropriate cyclotomic factor.
No CRT basis or coefficient independence premise is used. -/
theorem projection_invariant_of_frequency_cover (ps : List (ℕ × ZMod N))
    (h : ZMod N) (v : ZMod N → ℤ)
    (hc : ∀ k, fourier v k = 0 ∨ chi (k*h) = 1 ∨
      ∃ a ∈ ps, chi (k*a.2) = 1) :
    shift h (projection ps v) = projection ps v := by
  apply fourier_injective
  funext k
  rw [fourier_shift, fourier_projection]
  rcases hc k with hz|h1|⟨a,ha,h1⟩
  · simp [hz]
  · simp [h1]
  · have hm : multiplier a.1 a.2 k = 0 := multiplier_zero_of_phase_one _ _ _ h1
    have hp : (ps.map (fun a => multiplier a.1 a.2 k)).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨a,ha,hm⟩
    simp [hp]

#print axioms fourier_pair
#print axioms fourier_injective
#print axioms fourier_shift
#print axioms fourier_cut
#print axioms fourier_projection
#print axioms multiplier_zero_of_phase_one
#print axioms projection_invariant_of_frequency_cover

end CyclePilotProjection

