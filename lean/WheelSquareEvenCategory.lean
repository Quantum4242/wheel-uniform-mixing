import WheelSquareEvenLaw
import WheelTentMoments
import WheelSectorPhaseLaw

noncomputable section
namespace WheelSquareEvenCategory
open scoped BigOperators
open Finset AddChar WheelSquareEvenLaw WheelSquareCompensate WheelPhaseLaw WheelMeasureLaw WheelSquareGrid WheelSquareTag WheelGridMoments
open WheelSectorPhaseLaw WheelSectorCharacters WheelTentMoments WheelTentDensity WheelTentBudget CyclePilotCorrelatedCategories CyclePilotCharacterWindow CyclePilotCorrelation
set_option maxHeartbeats 1500000

/-- Normalize the exact positive rational kernel on either shifted clock
grid. Uniform probabilities are the special mixing parameter zero. -/
theorem tent_grid {s l:ℕ} [NeZero s] (he:s=2*l+3) (hl:31≤l)
    (v:Circle) (b:Bool) (k:ℤ) (hk:|k|≤3) :
    ∑ j:ZMod s,((P l (shiftedGrid v b j)/(s:ℝ)):ℂ)*(shiftedGrid v b j:ℂ)^k =
      if k=0 then 1 else (ρ l:ℂ) := by
  have hsc:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  simp only [shiftedGrid,Complex.ofReal_div,Complex.ofReal_natCast]
  simp_rw [div_mul_eq_mul_div,← sum_div]
  rw [matched he hl _ k hk]
  split_ifs <;> field_simp

theorem uniform_grid {s:ℕ} [NeZero s] (hs:3<s) (v:Circle) (b:Bool) (k:ℤ) (hk:|k|≤3) :
    ∑ j:ZMod s,(1/(s:ℂ))*(shiftedGrid v b j:ℂ)^k = if k=0 then 1 else 0 := by
  simp only [shiftedGrid]
  have hh:(3:ℤ)<s := by exact_mod_cast hs
  rw [← mul_sum,grid_sum _ _ (lt_of_le_of_lt hk hh)]
  have hsc:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  split_ifs <;> simp [hsc]

variable {n s:ℕ} [NeZero n] [NeZero s]
variable {A B:Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B] [AddCommGroup B]

/-- Generic square-clock construction with two independent finite
character categories and conditional matched clock-grid moments. -/
theorem category_law (hn:1<n) (hs:q n=(s:ℝ)) (hA:1<Fintype.card A) (hB:1<Fintype.card B)
    (f:ZMod n→A×B) (a:A×B) (ha:(2:ℤ) • a=f 0)
    (hd:Function.Injective (fun x:A×B=>(2:ℤ) • x)) (hf:sound lam f)
    (c d τ:ℝ) (hP:∀ u v,0≤mass (Fintype.card A) (Fintype.card B) c d u v)
    (W:J A B→Bool→ZMod s→ℝ) (hW:∀ x b j,0≤W x b j) (hW1:∀ x b,∑ j,W x b j=1)
    (hM:∀ x b (k:ℤ),|k|≤3→
      ∑ j:ZMod s,(W x b j:ℂ)*(shiftedGrid ((circleEquivComplex.symm (chi x)) a) b j:ℂ)^k=if k=0 then 1 else (τ:ℂ)) :
    ∃ (z:J A B×Bool×ZMod s→ClockPhase n) (w:J A B×Bool×ZMod s→ℝ),
      (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
      (∀ j,j≠0→finiteMoment z w 0 j=0) ∧
      (∀ j,j≠0→finiteMoment z w (-j) j=1) ∧
      ∀ i j,i≠0→j≠0→finiteMoment z w i j =
        (coherence c d (f i-f j):ℂ)*(if dLabel i=dLabel j then 1 else (τ:ℂ)) := by
  classical
  let p : J A B→ℝ := WheelSectorCharacters.w (mass (Fintype.card A) (Fintype.card B) c d)
  have hp:∀ x,0≤p x := fun x=>w_nonneg hA hB _ hP x
  have hp1:∑ x,p x=1 := w_mass hA hB _ (mass_sum _ _ _ _)
  obtain ⟨z,w,hw,hm,h0,hr,hc⟩ := finite_grid_law hn hs f a ha hd hf
    (fun x:J A B=>circleEquivComplex.symm (chi x)) p hp hp1 τ W hW hW1 hM
  refine ⟨z,w,hw,hm,h0,hr,?_⟩
  intro i j hi hj
  rw [hc i j hi hj]
  simp only [WheelLabelLaw.char_coe,p]
  rw [expectedChar hA hB c d]

#print axioms tent_grid
#print axioms uniform_grid
#print axioms category_law
end WheelSquareEvenCategory
