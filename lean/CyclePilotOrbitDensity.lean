import CyclePilotComplexWindow

/-! Full oriented legal phase approximation by genuine late positive times.
No real-frequency independence, transcendence, or Kronecker premise. -/
noncomputable section
namespace CyclePilotOrbitDensity
open Finset Complex CyclePilotComplexReadout CyclePilotComplexWindow
  CyclePilotWindowConnect CyclePilotWindowMass CyclePilotWindow
  CyclePilotWordPhaseAlgebra CyclePilotWordExpectation CyclePilotPhaseCriterion
  CyclePilotGeneralReadout
open scoped ComplexConjugate
variable {I : Type} [Fintype I]

theorem wordPhase_single (z : Phase (n:=I)) (i : I) :
    wordPhase z (singleWord i 1)=z i := by
  classical
  unfold wordPhase singleWord
  rw [prod_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem phase_rep_add (a : I→ℝ) (z : Phase (n:=I)) (hz : legal a z)
    (rep : ℝ→I→ℤ) (v : ℝ) (i : I)
    (hv : CyclePilotCharacterWindow.freq a (rep v)=v)
    (hu : CyclePilotCharacterWindow.freq a (rep (v+a i))=v+a i) :
    wordPhase z (rep (v+a i))=wordPhase z (rep v)*z i := by
  have he : CyclePilotCharacterWindow.freq a (rep (v+a i)) =
      CyclePilotCharacterWindow.freq a (rep v+singleWord i 1) := by
    rw [hu,CyclePilotCharacterWindow.freq_add,hv,freq_single]
    simp
  have htag := CyclePilotCharacterWindow.label_eq_of_freq_eq a (fun j=>Additive.ofMul (z j))
    (legal_sound a z hz) _ _ he
  have hh := congrArg Additive.toMul htag
  rw [tag_phase,tag_phase,wordPhase_add,wordPhase_single] at hh
  exact hh

private theorem coeff_same (b : ℝ→ℝ) (z : ℝ→Circle) (v : ℝ) :
    coeff b z v v = ((b v)^2:ℝ) := by
  unfold coeff
  rw [← Circle.coe_inv_eq_conj]
  calc
    _ = (b v:ℂ)*(b v:ℂ)*((↑((z v)⁻¹):ℂ)*(z v:ℂ)) := by ring
    _ = _ := by rw [←Circle.coe_mul,inv_mul_cancel,Circle.coe_one,mul_one]; push_cast; ring

private theorem coeff_shift (b : ℝ→ℝ) (z : ℝ→Circle) (u v : ℝ) (c : Circle)
    (h : z u=z v*c) :
    coeff b z v u = ((b v*b u:ℝ):ℂ)*(c:ℂ) := by
  unfold coeff
  rw [h,Circle.coe_mul,←Circle.coe_inv_eq_conj]
  calc
    _ = ((b v:ℂ)*(b u:ℂ))*((↑((z v)⁻¹):ℂ)*(z v:ℂ))*(c:ℂ) := by ring
    _ = _ := by rw [←Circle.coe_mul,inv_mul_cancel,Circle.coe_one,mul_one]; push_cast; rfl

/-- The oriented phase-error observables have exact probability-law moments
2(1-R(a_i)) on times past B. -/
theorem oriented_moments (a : I→ℝ) (z : Phase (n:=I)) (hz : legal a z)
    (n : ℕ) (hn : 0<n) (B : ℝ) (hB : 0≤B) :
    ∃ (T : List ℝ) (q : ℝ→ℝ), T≠[] ∧ (∀ t∈T,B<t) ∧
      (∀ t∈T,0≤q t) ∧ (T.map q).sum=1 ∧
      ∀ i,(T.map (fun t=>q t*(conj (z i:ℂ)*osc (a i) t).re)).sum =
        overlap n (generators a) (a i) := by
  classical
  obtain ⟨rep,hr⟩ := support_rep n a
  let A := generators a
  let S := boxSupport n A
  let b := amp n A
  let lab := fun v=>wordPhase z (rep v)
  let W : Finset ℝ := insert 0 (univ.image a)
  obtain ⟨T,hT,ht,hread⟩ := complexAnnihilator (freqs S W) B hB
  let D := CyclePilotComplexWindow.density S b lab
  have hlen : 0<(T.length:ℝ) := Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hT)
  have hmassC : read T (fun t=>(D t:ℂ))=(T.length:ℂ) := by
    have h := shifted_readout S b lab W T hread 0 (by simp [W])
    simp only [osc_zero,mul_one,add_zero] at h
    simp_rw [fun v=>coeff_same b lab v] at h
    have hs : (∑ v∈S,if v∈S then ((b v)^2:ℝ) else 0)=1 := by
      rw [←amp_mass n A hn]
      apply sum_congr rfl
      intro v hv
      simp [hv,b]
    have hsC : (∑ v∈S,if v∈S then (((b v)^2:ℝ):ℂ) else 0)=1 := by
      have hc := congrArg Complex.ofReal hs
      push_cast at hc
      simpa only [apply_ite,Complex.ofReal_zero] using hc
    simpa only [D,hsC,mul_one] using h
  have hm : (T.map D).sum=(T.length:ℝ) := by
    have h := congrArg Complex.re hmassC
    rw [read_real] at h
    simpa using h
  have hmoment (i : I) :
      read T (fun t=>(D t:ℂ)*osc (a i) t) =
        (T.length:ℂ)*(overlap n A (a i):ℂ)*(z i:ℂ) := by
    have hi : a i∈W := by simp [W]
    change read T (fun t=>(CyclePilotComplexWindow.density S b lab t:ℂ)*osc (a i) t)=_
    rw [shifted_readout S b lab W T hread (a i) hi,mul_assoc]
    congr 1
    have ho := intersection_overlap n A (a i)
    have hoc : (∑ v∈S,if v+a i∈S then ((b v*b (v+a i):ℝ):ℂ) else 0) =
        (overlap n A (a i):ℂ) := by
      have hc := congrArg Complex.ofReal ho
      push_cast at hc
      simpa only [apply_ite,Complex.ofReal_zero] using hc
    rw [←hoc, sum_mul]
    apply sum_congr rfl
    intro v hv
    by_cases h : v+a i∈S
    · rw [ite_eq_left h,ite_eq_left h]
      exact coeff_shift b lab _ _ _ (phase_rep_add a z hz rep v i (hr _ hv) (hr _ h))
    · simp [h]
  have ho (i : I) : (T.map (fun t=>D t*(conj (z i:ℂ)*osc (a i) t).re)).sum =
      (T.length:ℝ)*overlap n A (a i) := by
    have hh := congrArg (fun x : ℂ=>conj (z i:ℂ)*x) (hmoment i)
    have hfun : (fun t=>conj (z i:ℂ)*((D t:ℂ)*osc (a i) t)) =
        conj (z i:ℂ) • (fun t=>(D t:ℂ)*osc (a i) t) := rfl
    have hlin := (read T).map_smul (conj (z i:ℂ)) (fun t=>(D t:ℂ)*osc (a i) t)
    rw [smul_eq_mul,hmoment i,←hfun] at hlin
    have hcancel : conj (z i:ℂ)*((T.length:ℂ)*(overlap n A (a i):ℂ)*(z i:ℂ)) =
        (T.length:ℂ)*(overlap n A (a i):ℂ) := by
      rw [←Circle.coe_inv_eq_conj]
      calc
        _ = (T.length:ℂ)*(overlap n A (a i):ℂ)*((↑((z i)⁻¹):ℂ)*(z i:ℂ)) := by ring
        _ = _ := by rw [←Circle.coe_mul,inv_mul_cancel,Circle.coe_one,mul_one]
    rw [hcancel] at hlin
    have hre := congrArg Complex.re hlin
    rw [read_real] at hre
    simpa only [show ∀ t,conj (z i:ℂ)*((D t:ℂ)*osc (a i) t) =
      (D t:ℂ)*(conj (z i:ℂ)*osc (a i) t) by intro; ring,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.natCast_re,Complex.natCast_im] using hre
  obtain ⟨q,hq,hqm,hqobs⟩ := CyclePilotReal.realReweight T D
    (fun i t=>(conj (z i:ℂ)*osc (a i) t).re) (T.length:ℝ)
    (fun i=>overlap n A (a i)) hlen (fun t _=>density_nonneg S b lab t) hm ho
  exact ⟨T,q,hT,ht,hq,hqm,hqobs⟩

#print axioms oriented_moments
end CyclePilotOrbitDensity

