import WheelRationalMixture
import WheelSquareEvenCompensate
import WheelSquareEvenCategory

noncomputable section
namespace WheelSmallSquareCertificate
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelOddFamilies WheelSquareGrid
open WheelSectorCriterion WheelSectorCharacters WheelSectorPhaseLaw WheelRationalMixture CyclePilotCorrelatedCategories
set_option maxHeartbeats 1000000

/-- A small scalar certificate: only three integer windows of length
s−3 and four autocorrelations; no graph-sized phase table. -/
structure Cert (s M:ℕ) where
  row : Fin 3→ℕ→ℤ
  u : Fin 3→ℕ
  D : ℕ
  C : ℕ
  hs : 6≤s
  hD : 0<D
  hC : 0<C
  hcoeff : ∀ k:Fin 4,combined (s-3) row u k.val=if k.val=0 then (D:ℤ) else C
  c : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  hc : c≠0
  ha : 0≤a
  hb : 0<b
  hab : b+a=1
  haeq : a=4*c*(1-1/((C:ℝ)/D))
  hneg : 2+((s:ℝ)^2-5)*c<0
  hodd : 4*c+((s:ℝ)^2-7)*d=0
  hP : ∀ u v,0≤mass M M (c/(b*((C:ℝ)/D))) (d/(b*((C:ℝ)/D))) u v
  hQ : ∀ u v,0≤mass M M (1/4) (d/(4*c)) u v

theorem matched_grid {s M:ℕ} [NeZero s] (Z:Cert s M)
    (v:Circle) (b:Bool) (k:ℤ) (hk:|k|≤3) :
    ∑ j:ZMod s,(weight (s-3) Z.D Z.row Z.u (v⁻¹*rootSign s b) j:ℂ)*(shiftedGrid v b j:ℂ)^k =
      if k=0 then 1 else (((Z.C:ℝ)/Z.D):ℂ) := by
  have h:=Z.hs
  simpa [shiftedGrid,Complex.ofReal_div] using matched (s-3) Z.D Z.C (by omega) (by omega) Z.hD Z.row Z.u Z.hcoeff _ k hk

variable {m s M:ℕ} [NeZero (2*m)] [NeZero s] {A B:Type}
    [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B] [AddCommGroup B]

theorem realize (Z:Cert s M) (hn:9≤2*m) (hs:2*m+1=s^2) (hq:q (2*m)=(s:ℝ))
    (S:SectorPack (n:=2*m) (A:=A) (B:=B)) (ha:S.a.val%2=0)
    (hA:1<Fintype.card A) (hAM:Fintype.card A=M) (hBM:Fintype.card B=M)
    (B₀:ℝ) (hB₀:0≤B₀) : lateLaw (2*m) B₀ := by
  classical
  have hB:1<Fintype.card B := by omega
  let ρ:ℝ := Z.C/Z.D
  have hρ:0<ρ := div_pos (by exact_mod_cast Z.hC) (by exact_mod_cast Z.hD)
  have hsR : (2:ℝ)*m+1=(s:ℝ)^2 := by exact_mod_cast hs
  have hneg:2+((2*m:ℕ)-4:ℝ)*Z.c<0 := by
    push_cast
    rw [show (2:ℝ)*m-4=(s:ℝ)^2-5 by linarith]
    exact Z.hneg
  have hodd:4*Z.c+((2*m:ℕ)-6:ℝ)*Z.d=0 := by
    push_cast
    rw [show (2:ℝ)*m-6=(s:ℝ)^2-7 by linarith]
    exact Z.hodd
  let W : J A B→Bool→ZMod s→ℝ := fun x t j=>weight (s-3) Z.D Z.row Z.u ((circleEquivComplex.symm (chi x) S.one)⁻¹*rootSign s t) j
  have hW (x:J A B) (t:Bool) (j:ZMod s) : 0≤W x t j := weight_nonneg _ _ _ _ _ _
  have hWm (x:J A B) (t:Bool) (k:ℤ) (hk:|k|≤3) :
      ∑ j,(W x t j:ℂ)*(shiftedGrid (circleEquivComplex.symm (chi x) S.one) t j:ℂ)^k=if k=0 then 1 else (ρ:ℂ) := by
    simpa only [W,ρ,Complex.ofReal_div,Complex.ofReal_natCast] using matched_grid Z (circleEquivComplex.symm (chi x) S.one) t k hk
  have hW1 (x:J A B) (t:Bool) : ∑ j,W x t j=1 := by
    have h := hWm x t 0 (by decide)
    simp only [zpow_zero,mul_one,ite_true,← Complex.ofReal_sum] at h
    exact_mod_cast h
  let U : J A B→Bool→ZMod s→ℝ := fun _ _ _=>1/(s:ℝ)
  have hUm (x:J A B) (t:Bool) (k:ℤ) (hk:|k|≤3) :
      ∑ j,(U x t j:ℂ)*(shiftedGrid (circleEquivComplex.symm (chi x) S.one) t j:ℂ)^k=if k=0 then 1 else 0 := by
    have hh:=Z.hs
    simpa [U,Complex.ofReal_div] using WheelSquareEvenCategory.uniform_grid (by omega:3<s) (circleEquivComplex.symm (chi x) S.one) t k hk
  have hU1 (x:J A B) (t:Bool) : ∑ j,U x t j=1 := by
    have h := hUm x t 0 (by decide)
    simp only [zpow_zero,mul_one,ite_true,← Complex.ofReal_sum] at h
    exact_mod_cast h
  have hP (u v:Bool) : 0≤mass (Fintype.card A) (Fintype.card B) (Z.c/(Z.b*ρ)) (Z.d/(Z.b*ρ)) u v := by
    rw [hAM,hBM]; exact Z.hP u v
  have hQ (u v:Bool) : 0≤mass (Fintype.card A) (Fintype.card B) (1/4) (Z.d/(4*Z.c)) u v := by
    rw [hAM,hBM]; exact Z.hQ u v
  obtain ⟨z,w,hw,hw1,hz0,hzr,hzc⟩ := WheelSquareEvenCategory.category_law (by omega:1<2*m) hq hA hB S.f S.one S.hhalf S.hinj S.hs
      (Z.c/(Z.b*ρ)) (Z.d/(Z.b*ρ)) ρ hP W hW hW1 hWm
  obtain ⟨u,v,hv,hv1,hu0,hur,huc⟩ := WheelSquareEvenCategory.category_law (by omega:1<2*m) hq hA hB S.f S.one S.hhalf S.hinj S.hs
      (1/4) (Z.d/(4*Z.c)) 0 hQ U (by intro x t j; dsimp [U]; positivity) hU1 hUm
  exact WheelSquareEvenCompensate.from_two_laws S hn ha B₀ hB₀ Z.c Z.d ρ Z.a Z.b Z.hc hρ.ne' Z.hb Z.ha Z.hab Z.haeq hneg hodd
    z u w v hw hv hw1 hv1 hz0 hu0 hzc huc

#print axioms matched_grid
#print axioms realize
end WheelSmallSquareCertificate
