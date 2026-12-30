import CyclePilotComplexReadout

noncomputable section
namespace CyclePilotComplexWindow
open Finset Complex CyclePilotComplexReadout
open scoped ComplexConjugate

def coeff (b : ℝ→ℝ) (z : ℝ→Circle) (v u : ℝ) : ℂ :=
  (b v:ℂ)*(b u:ℂ)*conj (z v:ℂ)*(z u:ℂ)

def amplitude (S : Finset ℝ) (b : ℝ→ℝ) (z : ℝ→Circle) (t : ℝ) : ℂ :=
  ∑ v∈S,(b v:ℂ)*conj (z v:ℂ)*osc v t

def density (S : Finset ℝ) (b : ℝ→ℝ) (z : ℝ→Circle) (t : ℝ) : ℝ :=
  Complex.normSq (amplitude S b z t)

theorem density_nonneg (S : Finset ℝ) (b : ℝ→ℝ) (z : ℝ→Circle) (t : ℝ) :
    0≤density S b z t := Complex.normSq_nonneg _

theorem density_shift (S : Finset ℝ) (b : ℝ→ℝ) (z : ℝ→Circle) (w t : ℝ) :
    (density S b z t:ℂ)*osc w t =
      ∑ v∈S,∑ u∈S,coeff b z v u * osc (v-u+w) t := by
  rw [density, ← Complex.mul_conj]
  unfold amplitude
  rw [map_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply,osc_conj,coeff]
  rw [sub_eq_add_neg,osc_add,osc_add]
  ring

def freqs (S : Finset ℝ) (W : Finset ℝ) : Finset ℝ :=
  W.biUnion (fun w=>(S.product S).image (fun p=>p.1-p.2+w))

theorem freq_mem (S W : Finset ℝ) (w v u : ℝ) (hw : w∈W) (hv : v∈S) (hu : u∈S) :
    v-u+w∈freqs S W :=
  mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨(v,u),mem_product.mpr ⟨hv,hu⟩,rfl⟩⟩

/-- Unsymmetrized complex Fourier square: exactly one shifted support
partner contributes the constant coefficient in each row. -/
theorem shifted_readout (S : Finset ℝ) (b : ℝ→ℝ) (z : ℝ→Circle)
    (W : Finset ℝ) (T : List ℝ)
    (hz : ∀ w∈freqs S W,w≠0 → (T.map (osc w)).sum=0)
    (w : ℝ) (hw : w∈W) :
    read T (fun t => (density S b z t:ℂ)*osc w t) =
      (T.length:ℂ)*∑ v∈S,if v+w∈S then coeff b z v (v+w) else 0 := by
  classical
  have hfun : (fun t => (density S b z t:ℂ)*osc w t) =
      ∑ v∈S,∑ u∈S,coeff b z v u • osc (v-u+w) := by
    funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact density_shift S b z w t
  rw [hfun,map_sum]
  simp_rw [map_sum,map_smul,smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  by_cases h : v+w∈S
  · rw [ite_eq_left h,sum_eq_single (v+w)]
    · rw [read_osc T _ hz _ (freq_mem S W w v (v+w) hw hv h),
        show v-(v+w)+w=0 by ring,ite_eq_left rfl]
      ring
    · intro u hu hne
      rw [read_osc T _ hz _ (freq_mem S W w v u hw hv hu),ite_eq_right (by intro he; apply hne; linarith),mul_zero]
    · exact fun hh=>False.elim (hh h)
  · rw [ite_eq_right h,mul_zero]
    apply sum_eq_zero
    intro u hu
    rw [read_osc T _ hz _ (freq_mem S W w v u hw hv hu),ite_eq_right (by intro he; apply h; rwa [show v+w=u by linarith]),mul_zero]

#print axioms density_shift
#print axioms shifted_readout
end CyclePilotComplexWindow

