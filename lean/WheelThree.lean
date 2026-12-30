import WheelSpectrum
import ElementaryPhysical

noncomputable section
namespace WheelThree
open scoped Matrix Matrix.Norms.Operator
open WheelSpectrum ProductResonance

private theorem hc : ∀ a b : ZMod 3, CyclePilotFourier.adj a b = if a=b then 0 else 1 := by
  intro a b
  have he : (b=a+1 ∨ b=a-1) ↔ a≠b := by
    have hn1 : (1:ZMod 3)≠0 := by decide
    have hm1 : (-1:ZMod 3)≠0 := by decide
    have hcases (x:ZMod 3) : x=0 ∨ x=1 ∨ x=-1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    constructor
    · rintro (h|h) e
      · exact hn1 (by linear_combination -h-e)
      · exact hm1 (by linear_combination -h-e)
    · intro h
      rcases hcases (b-a) with h0|h1|h2
      · exact (h (by linear_combination -h0)).elim
      · exact Or.inl (by linear_combination h1)
      · exact Or.inr (by linear_combination h2)
  simp [CyclePilotFourier.adj,he]

/-- The reused complete-graph result is transported by a genuine
matrix-algebra equivalence, not by changing the evolution definition. -/
theorem wheel3_uniform_at (t:ℝ) (ht:Real.cos (4*t)= -1) (i j : V 3) :
    Complex.normSq (CyclePilotMatrix.evolution (H : Matrix (V 3) (V 3) ℂ)
      t i j)=1/4 := by
  classical
  obtain e : V 3 ≃ Fin 4 := Fintype.equivOfCardEq (by simp [ZMod.card])
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hR : Continuous R := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    exact continuous_id.matrix_elem (e.symm a) (e.symm b)
  have hH : R (H : Matrix (V 3) (V 3) ℂ)=completeAdj 4 := by
    ext a b
    change (H : Matrix (V 3) (V 3) ℂ) (e.symm a) (e.symm b) = _
    have hh (x y : V 3) : (H : Matrix (V 3) (V 3) ℂ) x y = if x=y then 0 else 1 := by
      rcases x with _|x <;> rcases y with _|y <;>
        simp [H,Matrix.of_apply,hc]
    rw [hh,completeAdj]
    simp
  have hevol : R (CyclePilotMatrix.evolution H t) =
      physicalEvolution (completeAdj 4) t := by
    unfold CyclePilotMatrix.evolution physicalEvolution
    change R.toRingHom (NormedSpace.exp _) = _
    calc
      _ = NormedSpace.exp (R ((Complex.I*(t:ℂ)) • H)) :=
        NormedSpace.map_exp R.toRingHom hR _
      _ = _ := by rw [map_smul,hH]
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ=>A (e i) (e j)) hevol
  change (CyclePilotMatrix.evolution H t) (e.symm (e i)) (e.symm (e j)) = _ at h
  simp only [Equiv.symm_apply_apply] at h
  rw [h,complete_probability_readout _ (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  rw [ht]
  unfold completeReadout
  split <;> norm_num

theorem wheel3_uniform (i j:V 3) :
    Complex.normSq (CyclePilotMatrix.evolution (H:Matrix (V 3) (V 3) ℂ) (Real.pi/4) i j)=1/4 :=
  wheel3_uniform_at (Real.pi/4) (by rw [show 4*(Real.pi/4)=Real.pi by ring, Real.cos_pi]) i j

#print axioms wheel3_uniform_at
#print axioms wheel3_uniform
end WheelThree

