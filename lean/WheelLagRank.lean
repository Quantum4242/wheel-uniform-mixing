import WheelOddLaw

noncomputable section
namespace WheelLagRank
open Finset Set MeasureTheory WheelPhaseLaw WheelMeasureLaw CyclePilotPhaseCriterion
variable {n : ℕ} [NeZero n]

/-- The reflection restriction on the rim phase vector holds on the
whole legal torus. Use density and a closed equality rather than
re-proving individual integer relations. -/
theorem coefficients_reflection (z : I n → Circle) (hz : legal frequencies z)
    (k : ZMod n) : coefficients z (-k)=coefficients z k := by
  have hm : z ∈ closure (timePhase frequencies '' Ioi 0) := by
    rw [CyclePilotOrbitClosure.legal_phase_closure _ _ (by rfl)]
    exact hz
  have hc : IsClosed {y : I n → Circle | coefficients y (-k)=coefficients y k} :=
    isClosed_eq (coefficients_continuous _) (coefficients_continuous _)
  apply closure_minimal _ hc hm
  rintro _ ⟨t,_,rfl⟩
  change coefficients (timePhase frequencies t) (-k)=coefficients (timePhase frequencies t) k
  simp only [coefficients_at_time,WheelPhysical.rimPhase,neg_eq_zero,CyclePilotCorrelation.eigenvalue_real,
    CyclePilotCorrelation.lam_neg]

theorem corr_reflection (v : ZMod n → ℂ) (hv : ∀ k,v (-k)=v k) (d:ZMod n) :
    WheelFourier.corr v (-d)=WheelFourier.corr v d := by
  unfold WheelFourier.corr
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k=>?_
  change v (k + -d) * starRingEnd ℂ (v k) = v (-k+d)*starRingEnd ℂ (v (-k))
  rw [← hv (k + -d),hv k]
  congr 2
  ring

theorem corr_real (v : ZMod n → ℂ) (hv : ∀ k,v (-k)=v k) (d : ZMod n) :
    (WheelFourier.corr v d).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold WheelFourier.corr
  rw [map_sum]
  refine Fintype.sum_equiv ((Equiv.addRight d).trans (Equiv.neg _)) _ _ fun k=>?_
  change starRingEnd ℂ (v (k+d)*starRingEnd ℂ (v k)) =
    v (-(k+d)+d)*starRingEnd ℂ (v (-(k+d)))
  rw [map_mul,Complex.conj_conj,show -(k+d)+d = -k by ring,hv,hv,mul_comm]

abbrev NZ (n : ℕ) := {d : ZMod n // d≠0}
def flip (d : NZ n) : NZ n := ⟨-d.val,neg_ne_zero.mpr d.property⟩

def symmetricReal : Submodule ℝ (Lags n) where
  carrier := {v | (∀ d,v (flip d)=v d) ∧ ∀ d,(v d).im=0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨fun d=>by simpa using congrArg₂ (·+·) (ha.1 d) (hb.1 d),
      fun d=>by simp [ha.2 d,hb.2 d]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨fun d=>by simp [ha.1 d],fun d=>by simp [Complex.real_smul,Complex.mul_im,ha.2 d]⟩

theorem range_in_symmetric : range (readout (n:=n)) ⊆ (symmetricReal (n:=n) : Set (Lags n)) := by
  rintro _ ⟨z,rfl⟩
  exact ⟨fun d=>corr_reflection _ (coefficients_reflection z.val z.property.1) d.val,
    fun d=>corr_real _ (coefficients_reflection z.val z.property.1) d.val⟩

private def representative (_hn : 3≤n) (i : Fin (n/2)) : NZ n :=
  ⟨(i.val+1:ℕ),by
    have hlt : i.val+1<n := by omega
    intro h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hh
    omega⟩

/-- One real lag per reflection orbit. The actual lag span therefore
has dimension at most floor(n/2), without assuming maximal rank. -/
theorem symmetric_rank (hn : 3≤n) :
    Module.finrank ℝ (symmetricReal (n:=n)) ≤ n/2 := by
  classical
  let S := symmetricReal (n:=n)
  let L : S →ₗ[ℝ] (Fin (n/2)→ℝ) :=
    { toFun := fun v i=>(v.val (representative hn i)).re
      map_add' := by intros; funext i; rfl
      map_smul' := by intros; funext i; simp [Complex.real_smul] }
  have hsmall (v : S) (hv : L v=0) (d : NZ n) (hd : d.val.val≤n/2) : v.val d=0 := by
    have hp : 0<d.val.val := ZMod.val_pos.mpr d.property
    let i : Fin (n/2) := ⟨d.val.val-1,by omega⟩
    have he : representative hn i=d := by
      apply Subtype.ext
      change (((i.val+1:ℕ):ZMod n))=d.val
      rw [show i.val+1=d.val.val by dsimp [i]; omega]
      exact ZMod.natCast_zmod_val _
    have hh := congrFun hv i
    change (v.val (representative hn i)).re=0 at hh
    rw [he] at hh
    exact Complex.ext hh (v.property.2 d)
  have hzero (v:S) (hv:L v=0) : v=0 := by
    apply Subtype.ext
    funext d
    change v.val d=0
    by_cases hd:d.val.val≤n/2
    · exact hsmall v hv d hd
    · have : NeZero d.val := ⟨d.property⟩
      have hh : (flip d).val.val≤n/2 := by
        change (-d.val).val≤n/2
        rw [ZMod.val_neg_of_ne_zero]
        omega
      rw [← v.property.1 d]
      exact hsmall v hv _ hh
  have hL : Function.Injective L := by
    intro x y h
    have hz : L (x-y)=0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (hzero (x-y) hz)
  simpa using LinearMap.finrank_le_finrank_of_injective hL

theorem actual_lag_rank (hn : 3≤n) :
    Module.finrank ℝ (Submodule.span ℝ (range (readout (n:=n)))) ≤ n/2 :=
  (Submodule.finrank_mono (Submodule.span_le.mpr range_in_symmetric)).trans (symmetric_rank hn)

/-- Uniform full-support phase certificate, with the stated
floor(n/2)+1 bound on genuine observation times. -/
theorem bounded_wheel_law (hn : 3≤n) (B : ℝ) (hB:0≤B)
    (μ : MeasureTheory.Measure (ClockPhase n)) [MeasureTheory.IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (hz : ∫ z,readout z ∂μ=0) :
    ∃ (K : Type) (_ : Fintype K) (t w : K → ℝ),
      Fintype.card K ≤ n/2+1 ∧ Function.Injective t ∧
      (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j : WheelSpectrum.V n, (∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ)
        (t k) i j))=1/(n+1:ℝ) := by
  obtain ⟨K,hK,t,w,hcard,ht,htB,hw,hm,hu⟩ :=
    exact_from_full_support hn B hB μ (WheelOddLaw.readout_integrable μ) hz
  let _ : Fintype K := hK
  exact ⟨K,hK,t,w,hcard.trans (Nat.add_le_add_right (actual_lag_rank hn) 1),ht,htB,hw,hm,hu⟩

#print axioms coefficients_reflection
#print axioms corr_reflection
#print axioms corr_real
#print axioms actual_lag_rank
#print axioms bounded_wheel_law
end WheelLagRank

