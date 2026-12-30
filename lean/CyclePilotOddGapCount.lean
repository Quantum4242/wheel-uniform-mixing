import CyclePilotMomentInterface

/-! Physical odd-cycle spectral equality and constant-moment interface. -/
noncomputable section
namespace CyclePilotOddGapCount
open Finset AddChar CyclePilotFourier CyclePilotCorrelation
open CyclePilotCosineAlgebra CyclePilotMomentInterface
variable {N : ℕ} [NeZero N]

/-- Equal real cycle eigenvalues occur exactly on a reflection pair. -/
theorem lam_eq_iff (a b : ZMod N) : lam a = lam b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have he : eigenvalue a = eigenvalue b := by rw [eigenvalue_real, eigenvalue_real, h]
    have ha : χ a * χ (-a) = 1 := by rw [← map_add_eq_mul]; simp
    have hb : χ b * χ (-b) = 1 := by rw [← map_add_eq_mul]; simp
    have hp : (χ a - χ b) * (χ a - χ (-b)) = 0 := by
      calc
        _ = χ a * (eigenvalue a - eigenvalue b) := by
          unfold eigenvalue
          linear_combination hb - ha
        _ = 0 := by rw [he, sub_self, mul_zero]
    rcases mul_eq_zero.mp hp with h1 | h2
    · exact Or.inl (ZMod.injective_stdAddChar (sub_eq_zero.mp h1))
    · exact Or.inr (ZMod.injective_stdAddChar (sub_eq_zero.mp h2))
  · rintro (rfl | rfl)
    · rfl
    · exact lam_neg b

/-- Cosine form of the spectrum (not an abstract label). -/
theorem lam_cos (k : ZMod N) : lam k = 2 * Real.cos (2 * Real.pi * k.val / N) := by
  unfold lam
  rw [eigenvalue_cos, Complex.ofReal_re]

/-- Exactly one reflection match at every nonzero odd-cycle displacement. -/
theorem unique_equal_gap (hodd : Odd N) (d : ZMod N) (hd : d ≠ 0) :
    ∃! k : ZMod N, lam (k+d) = lam k := by
  have hunit : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hodd.coprime_two_left
  obtain ⟨u, hu⟩ := hunit
  let k : ZMod N := (↑u⁻¹ : ZMod N) * (-d)
  have hk : (2 : ZMod N)*k = -d := by
    rw [← hu]
    simp [k, ← mul_assoc]
  have hke : k+d = -k := by linear_combination hk
  refine ⟨k, (lam_eq_iff _ _).2 (Or.inr hke), ?_⟩
  intro j hj
  rcases (lam_eq_iff _ _).1 hj with hh | hh
  · exfalso
    exact hd (by linear_combination hh)
  · have hjk : (2 : ZMod N)*j = 2*k := by linear_combination hh - hk
    rw [← hu] at hjk
    have hh' := congrArg (fun x : ZMod N => (↑u⁻¹ : ZMod N)*x) hjk
    simpa [← mul_assoc] using hh'

/-- The raw physical cosine list has one zero-frequency term and N−1
nonzero-frequency terms, with unit coefficients. -/
theorem constant_target_sum (hodd : Odd N) (d : ZMod N) (hd : d ≠ 0)
    (C v : ℝ) :
    ((correlationTerms d).map (fun q => q.1 * (if q.2 = 0 then C else v))).sum =
      C + ((N : ℝ)-1)*v := by
  classical
  obtain ⟨k, hk, huniq⟩ := unique_equal_gap hodd d hd
  have heq (j : ZMod N) : lam (j+d) - lam j = 0 ↔ j = k := by
    constructor
    · intro h
      exact huniq j (sub_eq_zero.mp h)
    · rintro rfl
      exact sub_eq_zero.mpr hk
  unfold correlationTerms
  simp only [List.map_map, Function.comp_def, one_mul]
  have hsum : (Finset.univ.toList.map (fun j : ZMod N =>
      if lam (j+d) - lam j = 0 then C else v)).sum =
      ∑ j : ZMod N, if lam (j+d) - lam j = 0 then C else v := by
    conv => rhs; rw [← Finset.univ.toList_toFinset, List.sum_toFinset _ Finset.univ.nodup_toList]
  rw [hsum]
  simp_rw [heq]
  have hterm (j : ZMod N) : (if j = k then C else v) = v + (if j = k then C-v else 0) := by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [sum_add_distrib]
  simp [ZMod.card]
  ring

/-- The one-constant nonzero-frequency target is sufficient in the
previously verified finite cosine density interface. -/
theorem finiteUniform_odd_constant_corrected (hn : 3 ≤ N) (hodd : Odd N)
    (P : Poly) (Ω : Finset ℝ) (ε : ℝ)
    (hct : ct P = 1) (hp : ∀ v ∈ Ω, 0 < v)
    (hbase : ∀ t, ε ≤ eval P t)
    (hmarg : 2 * ∑ v ∈ Ω, |(-1 / ((N : ℝ)-1)) - CyclePilotCorrection.moment P v| ≤ ε)
    (hcover : ∀ d : ZMod N, d ≠ 0 → ∀ q ∈ correlationTerms d,
      q.2 ≠ 0 → |q.2| ∈ Ω) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  apply finiteUniform_corrected hn P Ω (fun _ => -1 / ((N : ℝ)-1)) ε
    (by rw [hct]; norm_num) hp hbase hmarg hcover
  intro d hd
  rw [constant_target_sum hodd d hd, hct]
  have hN : (N : ℝ)-1 ≠ 0 := by
    have h : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    linarith
  field_simp
  ring

/-- The actual positive absolute Bohr gaps of the cycle, deduplicated. -/
def gapFrequencies (N : ℕ) [NeZero N] : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (ZMod N × ZMod N)).image
    (fun p => |lam (p.2+p.1) - lam p.2|)).filter (fun x => 0 < x)

theorem gapFrequencies_pos (v : ℝ) (hv : v ∈ gapFrequencies N) : 0 < v := by
  classical
  exact (Finset.mem_filter.mp hv).2

theorem gapFrequencies_cover (d : ZMod N) (q : Raw) (hq : q ∈ correlationTerms d)
    (hz : q.2 ≠ 0) : |q.2| ∈ gapFrequencies N := by
  classical
  unfold correlationTerms at hq
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨(d,k), Finset.mem_univ _, rfl⟩, abs_pos.mpr hz⟩

/-- No separate frequency-list or correlation equation assumptions remain:
only the normalized density, its pointwise floor, and the error budget
at the deduplicated physical frequencies are required. -/
theorem finiteUniform_odd_constant (hn : 3 ≤ N) (hodd : Odd N)
    (P : Poly) (ε : ℝ) (hct : ct P = 1) (hbase : ∀ t, ε ≤ eval P t)
    (hmarg : 2 * ∑ v ∈ gapFrequencies N,
      |(-1 / ((N : ℝ)-1)) - CyclePilotCorrection.moment P v| ≤ ε) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  exact finiteUniform_odd_constant_corrected hn hodd P (gapFrequencies N) ε hct
    gapFrequencies_pos hbase hmarg (fun d _ q hq hz => gapFrequencies_cover d q hq hz)

#print axioms gapFrequencies_pos
#print axioms gapFrequencies_cover
#print axioms finiteUniform_odd_constant
#print axioms constant_target_sum
#print axioms finiteUniform_odd_constant_corrected
#print axioms lam_eq_iff
#print axioms lam_cos
#print axioms unique_equal_gap
end CyclePilotOddGapCount
