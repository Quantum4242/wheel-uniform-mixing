import CyclePilotCorrelatedAbstractCharacters
import CyclePilotCorrelatedParity

/-! Generic physically exact correlated-parity sufficient condition for
four-divisible cycles with sound separating cyclic-sector labels. -/
noncomputable section
namespace CyclePilotCorrelatedCycle
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotCharacterWindow CyclePilotCorrelatedCategories CyclePilotCorrelatedAbstractCharacters
open CyclePilotCorrelatedParity CyclePilotPairPhaseReadout

variable {m : ℕ} [NeZero (2*m)]
variable {G H I J : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype I] [Fintype J]

def within (m : ℕ) : ℝ := -1/((m:ℝ)-1)
def cross (m : ℕ) : ℝ := 2/(((m:ℝ)-1)*((m:ℝ)-2))

theorem label_gap_kind
    (g : ZMod (2*m) → G × H)
    (hsep : ∀ x, if x.val%2=0 then (g x).2=0 else (g x).1=0)
    (hzero : ∀ x, g x=0 ↔ lam x=0)
    (hinj : ∀ x y, x.val%2=y.val%2 → g x=g y → lam x=lam y)
    (x y : ZMod (2*m)) (hz : lam x≠lam y) :
    g x-g y≠0 ∧
      ((g x-g y).1=0 ∨ (g x-g y).2=0 ↔
        x.val%2=y.val%2 ∨ lam x=0 ∨ lam y=0) := by
  classical
  by_cases he : x.val%2=y.val%2
  · refine ⟨fun h => hz (hinj x y he (sub_eq_zero.mp h)),?_⟩
    constructor
    · intro; exact Or.inl he
    · intro
      by_cases hx : x.val%2=0
      · have hy : y.val%2=0 := he.symm.trans hx
        have h₁ : (g x).2=0 := by simpa [hx] using hsep x
        have h₂ : (g y).2=0 := by simpa [hy] using hsep y
        right
        simp [h₁,h₂]
      · have hy : y.val%2≠0 := fun h => hx (he.trans h)
        have h₁ : (g x).1=0 := by simpa [hx] using hsep x
        have h₂ : (g y).1=0 := by simpa [hy] using hsep y
        left
        simp [h₁,h₂]
  · have hr : x.val%2=0 ∨ y.val%2=0 := by omega
    have ha (z : ZMod (2*m)) (h : (g z).1=0) : (g z).2=0 ↔ lam z=0 := by
      rw [← hzero]
      exact ⟨fun h' => Prod.ext h h',fun h' => congrArg Prod.snd h'⟩
    have hb (z : ZMod (2*m)) (h : (g z).2=0) : (g z).1=0 ↔ lam z=0 := by
      rw [← hzero]
      exact ⟨fun h' => Prod.ext h' h,fun h' => congrArg Prod.fst h'⟩
    rcases hr with hx|hy
    · have hy : y.val%2≠0 := by omega
      have h₁ : (g x).2=0 := by simpa [hx] using hsep x
      have h₂ : (g y).1=0 := by simpa [hy] using hsep y
      have hfst : (g x-g y).1=0 ↔ lam x=0 := by simp [h₂,hb x h₁]
      have hsnd : (g x-g y).2=0 ↔ lam y=0 := by simp [h₁,ha y h₂]
      refine ⟨?_,by simp only [hfst,hsnd,he,false_or]⟩
      intro h
      exact hz ((hfst.mp (congrArg Prod.fst h)).trans (hsnd.mp (congrArg Prod.snd h)).symm)
    · have hx : x.val%2≠0 := by omega
      have h₁ : (g x).1=0 := by simpa [hx] using hsep x
      have h₂ : (g y).2=0 := by simpa [hy] using hsep y
      have hfst : (g x-g y).1=0 ↔ lam y=0 := by simp [h₁,hb y h₂]
      have hsnd : (g x-g y).2=0 ↔ lam x=0 := by simp [h₂,ha x h₁]
      refine ⟨?_,by simp only [hfst,hsnd,he,false_or,or_comm]⟩
      intro h
      exact hz ((hsnd.mp (congrArg Prod.snd h)).trans (hfst.mp (congrArg Prod.fst h)).symm)

theorem finiteUniform_correlated [DecidableEq G] [DecidableEq H] (hm : 4≤m) (hme : Even m)
    (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (χ : I → AddChar G Circle) (ψ : J → AddChar H Circle)
    (hχ : ∀ x : G,x≠0 → ∑ u : I,ch (χ u) x = -1)
    (hψ : ∀ x : H,x≠0 → ∑ u : J,ch (ψ u) x = -1)
    (g : ZMod (2*m) → G × H)
    (hs : sound (fun x : ZMod (2*m) => lam x) g)
    (hsep : ∀ x, if x.val%2=0 then (g x).2=0 else (g x).1=0)
    (hzero : ∀ x, g x=0 ↔ lam x=0)
    (hinj : ∀ x y, x.val%2=y.val%2 → g x=g y → lam x=lam y)
    (hpos : ∀ s t, 0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1) (within m) (cross m) s t) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (2*m),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (2*m : ℕ) := by
  classical
  obtain ⟨ε,hε,hε1,q,hq,hq1,hmean⟩ := correlated_character_law hI hJ χ ψ hχ hψ (within m) (cross m) hpos
  apply finiteUniform_pair_target (by omega) g hs (jointChar χ ψ) q hq hq1 ε hε hε1
    (pairTarget (within m) (cross m)) (pairTarget_symm _ _)
  · intro x y hz
    rw [hmean]
    obtain ⟨hne,hkind⟩ := label_gap_kind g hsep hzero hinj x y hz
    unfold pairTarget
    by_cases h₁ : (g x-g y).1=0 <;> by_cases h₂ : (g x-g y).2=0
    · exact False.elim (hne (Prod.ext h₁ h₂))
    · have hk := hkind.mp (Or.inl h₁)
      simp only [if_pos h₁,if_neg h₂]
      rcases hk with hk|hk <;> simp [hk]
    · have hk := hkind.mp (Or.inr h₂)
      simp only [if_neg h₁,if_pos h₂]
      rcases hk with hk|hk <;> simp [hk]
    · have hk : ¬(x.val%2=y.val%2 ∨ lam x=0 ∨ lam y=0) := fun h => (hkind.mpr h).elim h₁ h₂
      rw [if_neg h₁,if_neg h₂,if_neg (not_or.mp hk).1,if_neg (not_or.mp hk).2]
  · intro d hd
    rw [correlated_target_sum hme d hd]
    have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
    unfold within cross
    split_ifs <;> push_cast <;>
      field_simp [show (m:ℝ)-1≠0 by linarith,show (m:ℝ)-2≠0 by linarith] <;> ring

#print axioms label_gap_kind
#print axioms finiteUniform_correlated
end CyclePilotCorrelatedCycle
