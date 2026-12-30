import CyclePilotExceptionGridCharges

/-! Exact ordinary/anomalous pair moments after the auxiliary filter.
The sole singleton-support exceptional term vanishes using the selected
third-root power moment of the base ensemble. -/
noncomputable section
namespace CyclePilotExceptionFilteredMoments
open scoped BigOperators ComplexConjugate
open Finset CyclePilotExceptionGrid CyclePilotExceptionGridCharges
open CyclePilotExceptionLayout CyclePilotExceptionRowFormula
variable {m p : ℕ} [NeZero m] [NeZero (2*m)] [NeZero p]
variable {R K J : Type} [Fintype R] [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]

def baseD (z : J→ZMod m→Circle) (q:J→ℝ) (i j:ZMod m) : ℂ :=
  ∑ a,(q a:ℂ)*(z a i:ℂ)*conj (z a j:ℂ)
def baseS (z : J→ZMod m→Circle) (q:J→ℝ) (i j:ZMod m) : ℂ :=
  ∑ a,(q a:ℂ)*(z a i:ℂ)*(z a j:ℂ)

def gridD (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ)
    (x y : ZMod m×ZMod p) : ℂ :=
  ∑ a,(q a:ℂ)*(bphase L (z a) x.1 x.2:ℂ)*conj (bphase L (z a) y.1 y.2:ℂ)

def gridS (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ)
    (x y : ZMod m×ZMod p) : ℂ :=
  ∑ a,(q a:ℂ)*(bphase L (z a) x.1 x.2:ℂ)*(bphase L (z a) y.1 y.2:ℂ)

theorem bphase_exception (L : Layout p R K) (z : ZMod m→Circle)
    (i : ZMod m) (b : ZMod p) (hb : b≠0) (hR:b∉regSet L) :
    bphase L z i b=1 := by
  obtain ⟨x,rfl⟩ := L.coord.surjective b
  rcases x with (u|⟨k,c⟩)|r
  · cases u
    exact False.elim (hb L.center_zero)
  · exact bphase_ordinary L z i k c
  · exact False.elim (hR ((mem_reg L _).2 ⟨r,rfl⟩))

theorem neg_power_zero (z : J→Circle) (q:J→ℝ) (r:ℤ)
    (h : ∑ a,(q a:ℂ)*((z a)^r:Circle)=0) :
    ∑ a,(q a:ℂ)*((z a)^(-r):Circle)=0 := by
  have hh := congrArg (starRingEnd ℂ) h
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at hh
  simp_rw [← Circle.coe_inv_eq_conj,← zpow_neg] at hh
  exact hh

theorem special_zero (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ)
    (hr : ∀ a i,z a (-i)=z a i)
    (hpow : ∑ a,(q a:ℂ)*((z a ((m/3:ℕ):ZMod m))^(Fintype.card R:ℤ):Circle)=0)
    (x y : ZMod m×ZMod p) (hs : Special L x y) : gridD L z q x y=0 := by
  have hneg := neg_power_zero (fun a=>z a ((m/3:ℕ):ZMod m)) q (Fintype.card R:ℤ) hpow
  rcases hs with ⟨hx,hy,hyR,hy0,hxi⟩|⟨hy,hx,hxR,hx0,hyj⟩
  · have hxi' (a:J) : z a x.1=z a ((m/3:ℕ):ZMod m) := by
      rcases hxi with h|h
      · rw [h]
      · rw [h,hr]
    unfold gridD
    simp_rw [hx,← L.center_zero,bphase_center,bphase_exception L _ _ _ hy hyR,Circle.coe_one,
      map_one,mul_one,hxi']
    exact hneg
  · have hyj' (a:J) : z a y.1=z a ((m/3:ℕ):ZMod m) := by
      rcases hyj with h|h
      · rw [h]
      · rw [h,hr]
    unfold gridD
    simp_rw [hy,← L.center_zero,bphase_center,bphase_exception L _ _ _ hx hxR,Circle.coe_one,
      mul_one,hyj',← Circle.coe_inv_eq_conj,zpow_neg,inv_inv]
    exact hpow

theorem gridD_equal (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ) (hqm:∑ a,q a=1)
    (hr : ∀ a i,z a (-i)=z a i) (x y:ZMod m×ZMod p) (h:x=y ∨ x= -y) :
    gridD L z q x y=1 := by
  have he (a:J) : bphase L (z a) x.1 x.2=bphase L (z a) y.1 y.2 := by
    rcases h with h|h
    · rw [h]
    · rw [h]; exact bphase_reflect L _ (hr a) _ _
  unfold gridD
  simp_rw [he,show ∀a:J,(q a:ℂ)*(bphase L (z a) y.1 y.2:ℂ)*conj (bphase L (z a) y.1 y.2:ℂ)=q a by
    intro a; rw [mul_assoc,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one,mul_one]]
  exact_mod_cast hqm

theorem filtered_difference (hm:Odd m) (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ)
    (hqm:∑ a,q a=1) (hr : ∀ a i,z a (-i)=z a i)
    (hpow : ∑ a,(q a:ℂ)*((z a ((m/3:ℕ):ZMod m))^(Fintype.card R:ℤ):Circle)=0)
    (x y:ZMod m×ZMod p) :
    (if cphase L x.1 x.2=cphase L y.1 y.2 then gridD L z q x y else 0)=
      differenceTarget (regSet L) (baseD z q) x y := by
  classical
  unfold differenceTarget
  by_cases hR:x.2∈regSet L ∧ y.2∈regSet L
  · obtain ⟨r,hrx⟩ := (mem_reg L _).mp hR.1
    obtain ⟨s,hry⟩ := (mem_reg L _).mp hR.2
    rw [if_pos hR,hrx,hry,cphase_regular,cphase_regular,if_pos rfl]
    unfold gridD baseD
    simp_rw [hrx,hry,bphase_regular]
  · rw [if_neg hR]
    by_cases he:x=y ∨ x= -y
    · have hc : cphase L x.1 x.2=cphase L y.1 y.2 := by
        rcases he with h|h
        · rw [h]
        · rw [h]; exact cphase_reflect L _ _
      rw [if_pos he,if_pos hc,gridD_equal L z q hqm hr x y he]
    · rw [if_neg he]
      by_cases hc:cphase L x.1 x.2=cphase L y.1 y.2
      · rcases charge_equal_cases hm L x y hc with h|h|h|h
        · exact False.elim (hR h)
        · exact False.elim (he (Or.inl h))
        · exact False.elim (he (Or.inr h))
        · rw [if_pos hc,special_zero L z q hr hpow x y h]
      · rw [if_neg hc]

theorem filtered_sum (hm:Odd m) (L : Layout p R K) (z : J→ZMod m→Circle) (q:J→ℝ)
    (x y:ZMod m×ZMod p) :
    (if cphase L x.1 x.2+cphase L y.1 y.2=0 then gridS L z q x y else 0)=
      sumTarget (regSet L) (baseS z q) x y := by
  classical
  unfold sumTarget
  have he := charge_sum_iff hm L x.1 y.1 x.2 y.2
  by_cases hR:x.2∈regSet L ∧ y.2∈regSet L
  · obtain ⟨r,hrx⟩ := (mem_reg L _).mp hR.1
    obtain ⟨s,hry⟩ := (mem_reg L _).mp hR.2
    rw [if_pos hR,if_pos (he.mpr hR)]
    unfold gridS baseS
    simp_rw [hrx,hry,bphase_regular]
  · rw [if_neg hR,if_neg (fun h=>hR (he.mp h))]

#print axioms special_zero
#print axioms filtered_difference
#print axioms filtered_sum
end CyclePilotExceptionFilteredMoments
