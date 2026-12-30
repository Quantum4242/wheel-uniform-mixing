import WheelTwiceOddPunctured
import CyclePilotCoreFiniteRetarget

noncomputable section
namespace WheelPuncturedLaw
open scoped BigOperators ComplexConjugate
open Finset CyclePilotCorrelation CyclePilotPhaseCriterion CyclePilotTwiceOddPhase CyclePilotTwiceOddHaar
open CyclePilotOddGapCount CyclePilotFiniteComplexHaar WheelOddFamilies WheelTwiceOddPunctured
set_option maxHeartbeats 1100000
variable {m:ℕ} [NeZero m]

def D (z:ZMod m→Circle) (h:ZMod m) : ℂ :=
  (∑ j,(z (j+h):ℂ)*conj (z j:ℂ))-(z h:ℂ)*conj (z 0:ℂ)
def S (z:ZMod m→Circle) (h:ZMod m) : ℂ :=
  (∑ j,(z (j+h):ℂ)*(z j:ℂ))-(z h:ℂ)*(z 0:ℂ)

structure Law (m:ℕ) [NeZero m] (J:Type) [Fintype J] (δ:ℝ) where
  weight : J→ℝ
  phase : J→ZMod m→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  legal : ∀ a,legal lam (phase a)
  reflect : ∀ a j,phase a (-j)=phase a j
  difference : ∀ h:ZMod m,h≠0→∑ a,(weight a:ℂ)*D (phase a) h= -(δ:ℂ)
  anomalous : ∀ h:ZMod m,∑ a,(weight a:ℂ)*S (phase a) h=0

section
variable {J K:Type} [Fintype J] [Fintype K] {δ ε:ℝ}

theorem Law.physical [NeZero (2*m)] (L:Law m J δ) (hm:3≤m) (ho:Odd m) (hδ:0<δ)
    (B:ℝ) (hB:0≤B) : lateLaw (2*m) B := by
  apply transfer hm ho L.phase L.legal L.reflect L.weight L.nonneg L.mass δ hδ _ _ B hB
  · intro h hh
    have he:=congrArg Complex.re (L.difference h hh)
    simpa [D,diffP,diffRow,dPair,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] using he
  · intro h
    have he:=congrArg Complex.re (L.anomalous h)
    simpa [S,sumP,sumRow,sPair,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] using he

def blend (A:Law m J δ) (B:Law m K ε) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    Law m (J⊕K) (t*δ+(1-t)*ε) where
  weight:=Sum.elim (fun j=>t*A.weight j) (fun k=>(1-t)*B.weight k)
  phase:=Sum.elim A.phase B.phase
  nonneg:=by rintro (j|k); exact mul_nonneg ht (A.nonneg j); exact mul_nonneg (by linarith) (B.nonneg k)
  mass:=by rw [Fintype.sum_sum_type]; simp [← mul_sum,A.mass,B.mass] <;> ring
  legal:=by rintro (j|k); exact A.legal j; exact B.legal k
  reflect:=by rintro (j|k) h; exact A.reflect j h; exact B.reflect k h
  difference:=by
    intro h hh
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,← mul_sum,A.difference h hh,B.difference h hh]
    push_cast <;> ring
  anomalous:=by
    intro h
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,← mul_sum,A.anomalous h,B.anomalous h,mul_zero,add_zero]

end

/-- Finite legal Haar reference for the punctured rows. The reference
has margin −1 and no anomalous correlations. -/
theorem reference [NeZero (2*m)] (ho:Odd m) : ∃ k:ℕ,Nonempty (Law m (Fin k×Fin 2) (-1)) := by
  classical
  let I:=ZMod m×ZMod m×Fin 2
  let ω:I→ℝ := fun i=>if i.2.2=0 then lam i.1-lam i.2.1 else lam i.1+lam i.2.1
  obtain ⟨n,t,w,hw,hm,havg⟩ := finite_exp_haar ω
  let z : Fin n×Fin 2→ZMod m→Circle := fun a=>timePhase lam (t a)
  have hd (x y:ZMod m) : ∑ a,(w a:ℂ)*(z a x:ℂ)*conj (z a y:ℂ)=if lam x=lam y then 1 else 0 := by
    have he (a:Fin n×Fin 2) : (z a x:ℂ)*conj (z a y:ℂ)=(Circle.exp ((lam x-lam y)*t a):ℂ) := by
      rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
      unfold z timePhase
      rw [← Circle.exp_neg,← Circle.exp_add]
      congr 2 <;> ring
    simp_rw [mul_assoc,he]
    simpa [ω,sub_eq_zero] using havg (x,y,(0:Fin 2))
  have hsum (x y:ZMod m) : ∑ a,(w a:ℂ)*(z a x:ℂ)*(z a y:ℂ)=0 := by
    have he (a:Fin n×Fin 2) : (z a x:ℂ)*(z a y:ℂ)=(Circle.exp ((lam x+lam y)*t a):ℂ) := by
      rw [← Circle.coe_mul]
      unfold z timePhase
      rw [← Circle.exp_add]
      congr 2 <;> ring
    simp_rw [mul_assoc,he]
    simpa [ω,show (1:Fin 2)≠0 by decide,odd_lam_add_ne_zero ho] using havg (x,y,(1:Fin 2))
  refine ⟨n,⟨⟨w,z,hw,hm,fun a=>timePhase_legal _ _,fun a j=>by simp [z,timePhase,lam_neg],?_,?_⟩⟩⟩
  · intro h hh
    unfold D
    simp_rw [mul_sub,sum_sub_distrib,mul_sum,← mul_assoc]
    rw [sum_comm,hd]
    simp_rw [hd]
    obtain ⟨j,hj,huniq⟩ := unique_equal_gap ho h hh
    rw [Finset.sum_eq_single j (fun b _ hb=>if_neg (fun he=>hb (huniq b he))) (by simp)]
    have hne:lam h≠lam (0:ZMod m) := by
      intro h; rcases (lam_eq_iff _ _).mp h with h|h <;> exact hh (by simpa using h)
    simp [hj,hne]
  · intro h
    unfold S
    simp_rw [mul_sub,sum_sub_distrib,mul_sum,← mul_assoc]
    rw [sum_comm,hsum]
    simp [hsum]

/-- Retarget any positive punctured margin downwards while preserving
the same physical attainability. -/
theorem retarget [NeZero (2*m)] {J:Type} [Fintype J] {δ:ℝ} (L:Law m J δ) (ho:Odd m)
    (hδ:0≤δ) (ε:ℝ) (hε:0≤ε) (hεδ:ε≤δ) :
    ∃ k:ℕ,Nonempty (Law m (J⊕(Fin k×Fin 2)) ε) := by
  obtain ⟨k,⟨R⟩⟩:=reference ho
  let t:ℝ := (ε+1)/(δ+1)
  have ht:0≤t := div_nonneg (by linarith) (by linarith)
  have ht1:t≤1 := (div_le_one (by linarith : 0<δ+1)).mpr (by linarith)
  have he:t*δ+(1-t)*(-1)=ε := by dsimp [t]; field_simp; ring
  exact ⟨k,⟨he ▸ blend L R t ht ht1⟩⟩

#print axioms Law.physical
#print axioms reference
#print axioms retarget
end WheelPuncturedLaw
