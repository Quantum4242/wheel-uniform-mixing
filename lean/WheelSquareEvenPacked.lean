import WheelSquareEvenCompensate
import WheelSquareEvenBudget

noncomputable section
namespace WheelSquareEvenPacked
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelOddFamilies WheelSquareEvenCategory WheelSquareEvenBudget WheelSquareEvenCompensate WheelSquareGrid
open WheelSectorCriterion WheelSectorCharacters WheelSectorPhaseLaw WheelTentDensity WheelTentBudget CyclePilotCorrelatedCategories
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {m:ℕ} [NeZero (2*m)] {A B:Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B] [AddCommGroup B]

/-- All large square-clock wheels admitting the existing small-sector
label pack. The graph-specific input is only the size/label certificate. -/
theorem from_pack {s l:ℕ} [NeZero s] (he:s=2*l+3) (hl:31≤l)
    (hs:q (2*m)=(s:ℝ)) (hm:2002≤m)
    (S:SectorPack (n:=2*m) (A:=A) (B:=B)) (ha:S.a.val%2=0)
    (hA:1<Fintype.card A) (hAB:Fintype.card A=Fintype.card B)
    (hsize:16*Fintype.card A≤15*m)
    (B₀:ℝ) (hB₀:0≤B₀) : lateLaw (2*m) B₀ := by
  classical
  have hB:1<Fintype.card B := hAB ▸ hA
  let T:ℝ := (m:ℝ)-2
  let M:ℝ := Fintype.card A
  have hT:2000≤T := by
    dsimp [T]
    have hh:(2002:ℝ)≤m := by exact_mod_cast hm
    linarith
  have hM:1<M := by dsimp [M]; exact_mod_cast hA
  have hMb:M≤15*(T+2)/16 := by
    apply (le_div_iff₀ (by norm_num:0<(16:ℝ))).mpr
    dsimp [M,T]
    have hh:(16:ℝ)*Fintype.card A≤15*(m:ℝ) := by exact_mod_cast hsize
    linarith
  obtain ⟨_,_,hρ,hρ1⟩:=budget l hl
  have hρ0:0<ρ l := by linarith
  obtain ⟨c,d,a,b,hc,hodd,ha0,hb,hab,haeq,hP,hQ⟩:=parameters T M (ρ l) hT hM hMb hρ hρ1
  have hcne:c≠0 := (hc.trans (div_neg_of_neg_of_pos (by norm_num: (-1:ℝ)<0) (by linarith))).ne
  have hneg:2+((2*m:ℕ)-4:ℝ)*c<0 := by
    have hT0:0<T := by linarith
    have hh: T*c< -1 := by
      have ht := mul_lt_mul_of_pos_left hc hT0
      rw [mul_comm T (-1/T),div_mul_cancel₀ _ hT0.ne'] at ht
      exact ht
    push_cast; dsimp [T] at hh; nlinarith
  have hodd':4*c+((2*m:ℕ)-6:ℝ)*d=0 := by push_cast; dsimp [T] at hodd; nlinarith
  let W : J A B→Bool→ZMod s→ℝ := fun x t j=>P l (shiftedGrid (circleEquivComplex.symm (chi x) S.one) t j)/(s:ℝ)
  have hW (x:J A B) (t:Bool) (j:ZMod s) : 0≤W x t j := div_nonneg (P_nonneg _ hl _) (by positivity)
  have hWm (x:J A B) (t:Bool) (k:ℤ) (hk:|k|≤3) :
      ∑ j,(W x t j:ℂ)*(shiftedGrid (circleEquivComplex.symm (chi x) S.one) t j:ℂ)^k=if k=0 then 1 else (ρ l:ℂ) :=
      by simpa only [W,Complex.ofReal_div,Complex.ofReal_natCast] using tent_grid he hl (circleEquivComplex.symm (chi x) S.one) t k hk
  have hW1 (x:J A B) (t:Bool) : ∑ j,W x t j=1 := by
    have h := hWm x t 0 (by decide)
    simp only [zpow_zero,mul_one,ite_true,← Complex.ofReal_sum] at h
    exact_mod_cast h
  let U : J A B→Bool→ZMod s→ℝ := fun _ _ _=>1/(s:ℝ)
  have hUm (x:J A B) (t:Bool) (k:ℤ) (hk:|k|≤3) :
      ∑ j,(U x t j:ℂ)*(shiftedGrid (circleEquivComplex.symm (chi x) S.one) t j:ℂ)^k=if k=0 then 1 else 0 := by
    simpa [U,Complex.ofReal_div] using uniform_grid (by omega:3<s) (circleEquivComplex.symm (chi x) S.one) t k hk
  have hU1 (x:J A B) (t:Bool) : ∑ j,U x t j=1 := by
    have h := hUm x t 0 (by decide)
    simp only [zpow_zero,mul_one,ite_true,← Complex.ofReal_sum] at h
    exact_mod_cast h
  have hP' (u v:Bool) : 0≤mass (Fintype.card A) (Fintype.card B) (c/(b*ρ l)) (d/(b*ρ l)) u v := by
    rw [← hAB]; exact (hP u v).le
  have hQ' (u v:Bool) : 0≤mass (Fintype.card A) (Fintype.card B) (1/4) (d/(4*c)) u v := by
    rw [← hAB]; exact (hQ u v).le
  obtain ⟨z,w,hw,hw1,hz0,hzr,hzc⟩ := category_law (by omega:1<2*m) hs hA hB S.f S.one S.hhalf S.hinj S.hs
      (c/(b*ρ l)) (d/(b*ρ l)) (ρ l) hP' W hW hW1 hWm
  obtain ⟨u,v,hv,hv1,hu0,hur,huc⟩ := category_law (by omega:1<2*m) hs hA hB S.f S.one S.hhalf S.hinj S.hs
      (1/4) (d/(4*c)) 0 hQ' U (by intro x t j; dsimp [U]; positivity) hU1 hUm
  exact from_two_laws S (by omega) ha B₀ hB₀ c d (ρ l) a b hcne hρ0.ne' hb ha0 hab haeq hneg hodd'
      z u w v hw hv hw1 hv1 hz0 hu0 hzc huc

#print axioms from_pack
end WheelSquareEvenPacked
