import CyclePilotCanonicalPowerAxis
import CyclePilotSimplexOdd
import CyclePilotPrimePowerPhysical

/-! Generic odd-cycle physical theorem from a strict finite spectral label;
gap words are synthesized from actual eigenvalue pairs. -/
noncomputable section
namespace CyclePilotAxis
open Finset CyclePilotCharacterWindow CyclePilotOddGapCount CyclePilotCorrelation
open CyclePilotSimplexOdd CyclePilotPrimePowerPhysical

variable {N : ℕ} [NeZero N] {F : Type*} [Fintype F] [DecidableEq F] [AddCommGroup F]

theorem finiteUniform_odd_reflection_label (hn : 3≤N) (ho : Odd N)
    (g : ZMod N → F)
    (hrel : ∀ v : ZMod N → ℤ, (∑ j, (v j:ℂ)*CyclePilotFourier.eigenvalue j)=0 →
      CyclePilotProjection.pair v g=0)
    (hinj : ∀ x y, g x=g y → y=x ∨ y= -x)
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<N) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  classical
  have hs : sound lam g := by
    intro w hw
    apply hrel w
    simp only [freq] at hw
    simp only [eigenvalue_real]
    exact_mod_cast hw
  have hg (v : ℝ) (hv : v∈gapFrequencies N) :
      ∃ w : ZMod N → ℤ, freq lam w=v ∧ tag g w≠0 := by
    unfold gapFrequencies at hv
    obtain ⟨himage,hpos⟩ := Finset.mem_filter.mp hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp himage
    have hn : lam (p.2+p.1) ≠ lam p.2 := by
      intro h
      rw [h,sub_self,abs_zero] at hpos
      exact (lt_irrefl 0) hpos
    have ht : g (p.2+p.1) ≠ g p.2 := by
      intro h
      apply hn
      exact ((lam_eq_iff _ _).mpr (hinj _ _ h)).symm
    by_cases h : 0 ≤ lam (p.2+p.1)-lam p.2
    · refine ⟨differenceWord (p.2+p.1) p.2,?_,?_⟩
      · simpa only [freq,zsmul_eq_mul,abs_of_nonneg h] using
          differenceWord_sum lam (p.2+p.1) p.2
      · rwa [tag,differenceWord_sum,sub_ne_zero]
    · refine ⟨differenceWord p.2 (p.2+p.1),?_,?_⟩
      · rw [freq]
        simp_rw [← zsmul_eq_mul]
        rw [differenceWord_sum,abs_of_neg (lt_of_not_ge h)]
        ring
      · rw [tag,differenceWord_sum,sub_ne_zero]
        exact Ne.symm ht
  let w : ℝ → ZMod N → ℤ := fun v =>
    if hv : v∈gapFrequencies N then Classical.choose (hg v hv) else 0
  have hw (v : ℝ) (hv : v∈gapFrequencies N) : freq lam (w v)=v := by
    simp only [w,dite_eq_left hv]
    exact (Classical.choose_spec (hg v hv)).1
  have hsep (v : ℝ) (hv : v∈gapFrequencies N) : tag g (w v)≠0 := by
    simp only [w,dite_eq_left hv]
    exact (Classical.choose_spec (hg v hv)).2
  exact finiteUniform_odd_simplex hn ho lam g hs hm hmn w hw hsep

theorem finiteUniform_odd_squarefree_coordinate (hn : 3≤N) (ho : Odd N)
    (hsq : Squarefree N)
    (g : (∀ i : PrimeAxis N, ZMod i.val) → F)
    (hs : ∀ x, g (fun i=> -x i)=g x)
    (hf : ∀ x i, ∑ y : ZMod i.val, g (Function.update x i y)=0)
    (hinj : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i))
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<N) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  obtain ⟨hr,hi⟩ := odd_squarefree_axis_certificate (by omega) ho hsq g hs hf hinj
  exact finiteUniform_odd_reflection_label hn ho _ hr hi hm hmn

theorem finiteUniform_odd_power_coordinate (hn : 3≤N) (ho : Odd N)
    (g : (∀ i : PrimeAxis N, ZMod (primePowerLower i*i.val)) → F)
    (hs : ∀ x, g (fun i=> -x i)=g x)
    (hf : ∀ x i, ∑ l : Fin i.val,
      g (Function.update x i (x i+(l:ℕ) • (primePowerLower i:ZMod (primePowerLower i*i.val))))=0)
    (hinj : ∀ x y, g x=g y → y=x ∨ y=(fun i=> -x i))
    (hm : 1<Fintype.card F) (hmn : Fintype.card F<N) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1 / N := by
  obtain ⟨hr,hi⟩ := odd_prime_power_axis_certificate (by omega) ho g hs hf hinj
  exact finiteUniform_odd_reflection_label hn ho _ hr hi hm hmn

#print axioms finiteUniform_odd_power_coordinate
#print axioms finiteUniform_odd_reflection_label
#print axioms finiteUniform_odd_squarefree_coordinate
end CyclePilotAxis

