import CyclePilotSamplingCompression
import CyclePilotWeighted

noncomputable section
namespace CyclePilotCycleSupport
open Finset AddChar CyclePilotFourier CyclePilotCorrelation CyclePilotWeighted
variable {N : ℕ} [NeZero N]

theorem correlation_neg (d : ZMod N) (t : ℝ) : R (-d) t = R d t := by
  unfold R
  refine Fintype.sum_equiv (Equiv.addRight (-d)) _ _ fun k => ?_
  change Real.cos (t * (lam (k + -d) - lam k)) =
    Real.cos (t * (lam ((k + -d) + d) - lam (k + -d)))
  rw [show k + -d + d = k by ring]
  rw [← Real.cos_neg (t * (lam k - lam (k + -d)))]
  congr 1
  ring

/-- Every nonzero cyclic distance is represented among 1,...,floor(N/2)
up to reversal. -/
theorem distance_rep (d : ZMod N) (hd : d ≠ 0) :
    ∃ k : Fin (N / 2), d = ((k.val + 1 : ℕ) : ZMod N) ∨
      -d = ((k.val + 1 : ℕ) : ZMod N) := by
  have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd ((ZMod.val_eq_zero d).mp h))
  have hlt := ZMod.val_lt d
  by_cases h : d.val ≤ N / 2
  · refine ⟨⟨d.val - 1, by omega⟩, Or.inl ?_⟩
    rw [show d.val - 1 + 1 = d.val by omega, ZMod.natCast_zmod_val]
  · have hneg : (-d).val = N - d.val := by simp [ZMod.neg_val, hd]
    refine ⟨⟨N - d.val - 1, by omega⟩, Or.inr ?_⟩
    rw [show N - d.val - 1 + 1 = (-d).val by omega, ZMod.natCast_zmod_val]

/-- A zero-correlation law can be compressed to the sharp ambient-dimension
upper bound without changing the underlying physical times. -/
theorem compress_correlation_law (hn : 3 ≤ N) (T : List ℝ) (p : ℝ → ℝ)
    (hp : ∀ t ∈ T, 0 ≤ p t) (ht : ∀ t ∈ T, 0 < t)
    (hm : (T.map p).sum = 1)
    (hz : ∀ d : ZMod N, d ≠ 0 → (T.map (fun t => p t * R d t)).sum = 0) :
    ∃ S : Finset ℝ, ∃ q : ℝ → ℝ,
      S.Nonempty ∧ S.card ≤ N / 2 + 1 ∧
      (∀ t ∈ S, t ∈ T ∧ 0 < t ∧ 0 < q t) ∧
      ∑ t ∈ S, q t = 1 ∧
      ∀ i j : ZMod N,
        ∑ t ∈ S, q t * Complex.normSq (CyclePilotMatrix.evolution adj t i j) = 1 / N := by
  classical
  let f : ℝ → Fin (N/2) → ℝ := fun t k => R ((k.val+1 : ℕ) : ZMod N) t
  obtain ⟨S, q, hs, hc, hsub, hq, hmo⟩ :=
    CyclePilotSamplingCompression.compress_list T p f hp ht hm
  have hzero (k : Fin (N/2)) : ((k.val + 1 : ℕ) : ZMod N) ≠ 0 := by
    have hlt : k.val + 1 < N := by have := k.isLt; omega
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at he
    omega
  have hnew (d : ZMod N) (hd : d ≠ 0) :
      (S.toList.map (fun t => q t * R d t)).sum = 0 := by
    obtain ⟨k, hk | hk⟩ := distance_rep d hd
    · rw [hk, sum_map_toList]
      change ∑ t ∈ S, q t * f t k = 0
      rw [hmo, show (T.map (fun t => p t * f t k)).sum = 0 from hz _ (hzero k)]
    · rw [sum_map_toList]
      simp_rw [← correlation_neg d, hk]
      change ∑ t ∈ S, q t * f t k = 0
      rw [hmo, show (T.map (fun t => p t * f t k)).sum = 0 from hz _ (hzero k)]
  refine ⟨S, q, hs, by simpa only [Fintype.card_fin] using hc, hsub, hq, ?_⟩
  intro i j
  rw [← sum_map_toList]
  exact weightedUniform hn S.toList q (by rwa [sum_map_toList]) hnew i j

#print axioms correlation_neg
#print axioms distance_rep
#print axioms compress_correlation_law
end CyclePilotCycleSupport
