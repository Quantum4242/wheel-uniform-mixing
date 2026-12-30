import CyclePilotWordExpectation

/-! Unsymmetrized complex finite exponential readout, using the same
verified half-period cancellation kernel as the cosine machinery. -/
noncomputable section
namespace CyclePilotComplexReadout
open Finset Complex
open scoped ComplexConjugate

def osc (w t : ℝ) : ℂ := (Circle.exp (w*t):ℂ)

theorem osc_add (w v t : ℝ) : osc (w+v) t=osc w t*osc v t := by
  rw [osc,add_mul,Circle.exp_add,Circle.coe_mul]
  rfl

theorem osc_time_add (w t u : ℝ) : osc w (t+u)=osc w t*osc w u := by
  rw [osc,mul_add,Circle.exp_add,Circle.coe_mul]
  rfl

theorem osc_zero (t : ℝ) : osc 0 t=1 := by simp [osc]

theorem osc_conj (w t : ℝ) : conj (osc w t)=osc (-w) t := by
  simp only [osc,neg_mul,Circle.exp_neg,Circle.coe_inv_eq_conj]

theorem osc_half (w : ℝ) (hw : w≠0) : osc w (Real.pi/|w|) = -1 := by
  by_cases h : 0≤w
  · rw [osc,abs_of_nonneg h,show w*(Real.pi/w)=Real.pi by field_simp,Circle.coe_exp,Complex.exp_pi_mul_I]
  · rw [osc,abs_of_neg (lt_of_not_ge h),show w*(Real.pi/(-w))= -Real.pi by field_simp,
      Circle.coe_exp,Complex.ofReal_neg,neg_mul,Complex.exp_neg_pi_mul_I]

/-- Common finite positive-time sample list, annihilating all requested
nonzero complex frequencies. The sample times may be required arbitrarily late. -/
theorem complexAnnihilator (S : Finset ℝ) (B : ℝ) (hB : 0≤B) :
    ∃ T : List ℝ, T≠[] ∧ (∀ t∈T,B<t) ∧
      ∀ w∈S, w≠0 → (T.map (osc w)).sum=0 := by
  classical
  let F := {w:ℝ // w≠0}
  let L : List F := (S.filter (·≠0)).attach.toList.map
    (fun w=>⟨w.1,((Finset.mem_filter (p := fun x : ℝ => x≠0)).mp w.2).2⟩)
  obtain ⟨T,hT,ht,hz⟩ := CyclePilotAbstract.finiteAnnihilator
    (R := ℂ) (fun t:ℝ=>B<t) (B+1) (by linarith)
    (fun (w:F) t=>t+Real.pi/|w.1|) (fun (w:F) a=>Real.pi/|w.1|+a)
    (fun (w:F) t a=>osc w.1 (t+a))
    (by intro w t ht; exact lt_trans ht (lt_add_of_pos_right _ (div_pos Real.pi_pos (abs_pos.mpr w.2))))
    (by intro v w t a; simp [add_assoc])
    (by intro w t a
        rw [show t+Real.pi/|w.1|+a=t+a+Real.pi/|w.1| by ring,
          osc_time_add w.1 (t+a) (Real.pi/|w.1|),osc_half w.1 w.2,mul_neg_one,add_neg_cancel]) L
  refine ⟨T,hT,ht,?_⟩
  intro w hw hn
  have hmem : (⟨w,hn⟩:F)∈L := by
    apply List.mem_map.mpr
    let u : {x // x ∈ (S.filter (·≠0))} :=
      ⟨w,mem_filter.mpr ⟨hw,hn⟩⟩
    exact ⟨u,by simp, rfl⟩
  simpa only [add_zero] using hz ⟨w,hn⟩ hmem 0

def read (T : List ℝ) : (ℝ→ℂ)→ₗ[ℂ]ℂ where
  toFun f := (T.map f).sum
  map_add' f g := by
    change (T.map (fun t=>f t+g t)).sum=_
    rw [List.sum_map_add]
  map_smul' a f := by
    change (T.map (fun t=>a*f t)).sum=a*(T.map f).sum
    rw [List.sum_map_mul_left]

theorem read_osc (T : List ℝ) (S : Finset ℝ)
    (hz : ∀ w∈S,w≠0 → (T.map (osc w)).sum=0)
    (w : ℝ) (hw : w∈S) :
    read T (osc w) = if w=0 then (T.length:ℂ) else 0 := by
  by_cases h : w=0
  · subst w
    change (T.map (osc 0)).sum=if (0:ℝ)=0 then (T.length:ℂ) else 0
    simp_rw [show osc 0=(fun _=>1) by funext t; exact osc_zero t]
    simp
  · simpa [read,h] using hz w hw h

theorem read_real (T : List ℝ) (f : ℝ→ℂ) :
    (read T f).re=(T.map (fun t=>(f t).re)).sum := by
  induction T with
  | nil => simp [read]
  | cons t T ih =>
    change (f t+(T.map f).sum).re=(f t).re+(T.map (fun t=>(f t).re)).sum
    rw [Complex.add_re]
    exact congrArg (fun x=> (f t).re+x) ih

#print axioms complexAnnihilator
#print axioms read_osc
#print axioms read_real
end CyclePilotComplexReadout

