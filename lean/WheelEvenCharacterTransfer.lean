import WheelEvenSeedLaw
import WheelSectorCharacters

noncomputable section
namespace WheelEvenCharacterTransfer
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelEvenSeedLaw WheelEvenMoments WheelOddFamilies WheelLabelLaw WheelOddReference CyclePilotCharacterWindow CyclePilotCorrelation
set_option maxHeartbeats 2000000

/-- A fair clock sign converts any separating character distribution,
including signed charge labels, into a physical even-wheel law. -/
theorem from_chars {m:ℕ} [NeZero (2*m)] {F A:Type} [AddCommGroup F] [Fintype F] [DecidableEq F] [Fintype A]
    (hn:5≤2*m) (hq:sound frequencies (qtag (n:=2*m)))
    (g:I (2*m)→F) (hg:sound frequencies g) (hg0:g (.inl ())=0)
    (ψ:A→AddChar F ℂ) (v:A→ℝ) (hv:∀ a,0≤v a) (hmass:∑ a,v a=1)
    (c:ℝ) (hc:2+((2*m:ℕ)-4:ℝ)*c<0)
    (hmean:∀ i j:ZMod (2*m),i≠0→j≠0→lam i≠lam j→
      ∑ a,(v a:ℂ)*ψ a (g (r i)-g (r j))=if i.val%2=j.val%2 then (c:ℂ) else 0)
    (B:ℝ) (hB:0≤B) : lateLaw (2*m) B := by
  classical
  let K := A×Bool
  let z : K→ClockPhase (2*m) := fun k=>legalAtom g hg hq hg0 (ψ k.1) k.2
  let w : K→ℝ := fun k=>v k.1/2
  have hw : ∀ k,0≤w k := fun k=>div_nonneg (hv k.1) (by norm_num)
  have hw1 : ∑ k,w k=1 := by
    simp only [K,Fintype.sum_prod_type,Fintype.sum_bool,w]
    simp_rw [show ∀ x:ℝ,x/2+x/2=x by intro x; ring]
    exact hmass
  let M : ZMod (2*m)→ZMod (2*m)→ℂ := fun i j=>∑ k,(w k:ℂ)*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)
  have hzero₁ (j:ZMod (2*m)) (hj:j≠0) : M 0 j=0 := by
    simp only [M,K,Fintype.sum_prod_type,w,z,legalAtom]
    apply sum_eq_zero
    intro a _
    simp only [Fintype.sum_bool,atom_nonzero _ _ _ j hj]
    rw [atom_zero_flip]
    ring
  have hzero₂ (j:ZMod (2*m)) (hj:j≠0) : M j 0=0 := by
    have h := congrArg (starRingEnd ℂ) (hzero₁ j hj)
    simp only [M,map_sum,map_mul,map_zero,Complex.conj_ofReal,Complex.conj_conj] at h ⊢
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have heq (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (he:lam i=lam j) : M i j=1 := by
    have he' (k:K) : coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)=1 := by
      rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp he with h|h
      · subst i; simp [coefficients,hj,Complex.mul_conj,Circle.normSq_coe]
      · rw [h,WheelLagRank.coefficients_reflection _ (z k).property.1 j]
        simp [coefficients,hj,Complex.mul_conj,Circle.normSq_coe]
    simp_rw [M,mul_assoc,he',mul_one]
    exact_mod_cast hw1
  have hne (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (he:lam i≠lam j) :
      M i j=if i.val%2=j.val%2 then (c:ℂ) else 0 := by
    unfold M
    rw [Fintype.sum_prod_type]
    have hh (a:A) : ∑ b:Bool,(w (a,b):ℂ)*coefficients (z (a,b)).val i*starRingEnd ℂ (coefficients (z (a,b)).val j)=
        (v a:ℂ)*ψ a (g (r i)-g (r j)) := by
      simp only [w,z,legalAtom,mul_assoc,atom_pair _ _ _ _ _ hi hj,Fintype.sum_bool,Complex.ofReal_div,Complex.ofReal_ofNat]
      ring
    simp_rw [hh]
    exact hmean i j hi hj he
  let δ : ℝ := -(2+((2*m:ℕ)-4:ℝ)*c)
  apply negative_even hn hq B hB z w hw hw1 δ (by dsimp [δ]; linarith)
  intro d
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,Complex.real_smul,readout,lags,WheelFourier.corr]
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc]
  change (∑ j,M (j+d.val) j)=_
  rw [punctured_parity M c 0 hzero₁ hzero₂ heq hne d.val d.property]
  by_cases h:d.val.val%2=0 <;> simp [h,δ] <;> push_cast <;> ring

#print axioms from_chars
end WheelEvenCharacterTransfer
