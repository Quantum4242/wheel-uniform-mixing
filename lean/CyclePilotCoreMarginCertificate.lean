import CyclePilotCoreMarginMoments

noncomputable section
set_option maxHeartbeats 1500000
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate AddChar
open scoped ComplexConjugate
variable {N Q : ℕ} [NeZero N] [NeZero Q]
variable {J C : Type} [Fintype J] [Fintype C] [Nonempty C]

/-- Exact finite phase-law certificate: checked divisor aggregates
and marginal counts imply the complex negative ordinary margin,
zero anomalous moments, and true distinguished power cancellation. -/
def coreFromAggregates (hn : 1<N) (ho : Odd N) (hd : 3∣N)
    (s : C→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (num den L scale : ℤ) (hden : 0<den) (hL : 0<L) (hscale : 0<scale)
    (KD KS : ZMod Q→ZMod Q→ℤ)
    (hKD : ∀ x y,∑ c,ZMod.stdAddChar (s c*(x-y)) =
      (Fintype.card C:ℂ)*(KD x y:ℂ)/(scale:ℂ))
    (hKS : ∀ x y,∑ c,ZMod.stdAddChar (s c*(x+y)) =
      (Fintype.card C:ℂ)*(KS x y:ℂ)/(scale:ℂ))
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a p,p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hW : ∀ a,0≤W a) (hLsum : ∑ a,W a=L)
    (hD : ∀ v∈N.divisors,
      aggregate v (fun h=>den*weightedRow KD t W h) =
        aggregate v (scaledTarget (N:=N) num den L scale))
    (hS : ∀ v∈N.divisors,aggregate v (weightedRow KS t W)=0)
    (hmarg : ∀ r : ZMod Q,(Q:ℤ)*marginalWeight s t W r=(Fintype.card C:ℤ)*L) :
    CoreMarginLaw N (TwirlIndex N J C) ((num:ℝ)/(den:ℝ)) Q where
  weight := twirlWeight W L
  phase := twirlPhase s t
  nonneg := twirl_weight_nonneg W L hL hW
  mass := twirl_weight_mass W L hL hLsum
  legal := twirl_legal hn ho s t hs hf
  reflect := twirl_reflect s t hs
  difference := by
    intro h hh
    rw [twirl_diff s t W L scale hL hscale KD hKD]
    have he := orbit_target (fun h=>den*weightedRow KD t W h)
      (scaledTarget num den L scale) (scaledTarget_unit num den L scale) hD h
    have hmul : orbitSum (fun h=>den*weightedRow KD t W h) h =
        den*orbitSum (weightedRow KD t W) h := by simp [orbitSum,mul_sum]
    rw [hmul,scaledTarget,ite_eq_right hh] at he
    have hc : (den:ℂ)*(orbitSum (weightedRow KD t W) h:ℂ)=
        (Fintype.card (UnitIndex N):ℂ)*(-((scale:ℂ)*(num:ℂ)*(L:ℂ))) := by
      exact_mod_cast he
    have hU : (Fintype.card (UnitIndex N):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
    have hL' : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    have hs' : (scale:ℂ)≠0 := by exact_mod_cast hscale.ne'
    have hd' : (den:ℂ)≠0 := by exact_mod_cast hden.ne'
    push_cast
    field_simp
    linear_combination hc
  anomalous := by
    intro h
    rw [twirl_sum s t W L scale hL hscale KS hKS]
    have he := orbit_target (weightedRow KS t W) (fun _=>0) (by simp)
      (fun v hv=>by simpa [aggregate] using hS v hv) h
    simp [he]
  distinguished := twirl_marginal hd s t W L hs hmarg

/-- Sixth roots, averaging both the phase and its complex conjugate. -/
def signs6 : Fin 2→ZMod 6 := ![1,5]

theorem signs6_spec (z : ZMod 6) :
    (∑ c : Fin 2,ZMod.stdAddChar (signs6 c*z))=(cos2 z:ℂ) := by
  rw [Fin.sum_univ_two,show signs6 0=1 by rfl,show signs6 1=-1 by decide,one_mul,neg_one_mul]
  have hn : ZMod.stdAddChar (-z)=conj (ZMod.stdAddChar z) := by
    rw [ZMod.stdAddChar_apply,map_neg_eq_inv,Circle.coe_inv_eq_conj,← ZMod.stdAddChar_apply]
  rw [hn]
  apply Complex.ext
  · simpa [Complex.add_re,Complex.conj_re,two_mul] using (cos2_correct z).symm
  · simp

variable {J : Type} [Fintype J]
def fastDiff6Total (v : ℕ) (t : J→ZMod N→ZMod 6) (W : J→ℤ) : ℤ :=
  if hv : 0<v then
    letI : NeZero v := ⟨hv.ne'⟩
    fastDiff6 v t W
  else 0

def fastSum6Total (v : ℕ) (t : J→ZMod N→ZMod 6) (W : J→ℤ) : ℤ :=
  if hv : 0<v then
    letI : NeZero v := ⟨hv.ne'⟩
    fastSum6 v t W
  else 0

/-- The small sixth-root seed theorem uses only the two fast integer
bucket aggregates, local legal-label tests, and exact marginal counts. -/
def sixthCore (hn : 1<N) (ho : Odd N) (hd : 3∣N)
    (t : J→ZMod N→ZMod 6) (W : J→ℤ)
    (num den L : ℤ) (hden : 0<den) (hL : 0<L)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a p,p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hW : ∀ a,0≤W a) (hLsum : ∑ a,W a=L)
    (hD : ∀ v∈N.divisors,den*fastDiff6Total v t W =
      2*aggregate v (scaledTarget (N:=N) num den L 2))
    (hS : ∀ v∈N.divisors,fastSum6Total v t W=0)
    (hmarg : ∀ r : ZMod 6,3*marginalWeight signs6 t W r=L) :
    CoreMarginLaw N (TwirlIndex N J (Fin 2)) ((num:ℝ)/(den:ℝ)) 6 := by
  have hKD (x y : ZMod 6) : (∑ c : Fin 2,ZMod.stdAddChar (signs6 c*(x-y))) =
      (Fintype.card (Fin 2):ℂ)*(diff6 x y:ℂ)/(2:ℂ) := by
    rw [signs6_spec,diff6]
    norm_num
  have hKS (x y : ZMod 6) : (∑ c : Fin 2,ZMod.stdAddChar (signs6 c*(x+y))) =
      (Fintype.card (Fin 2):ℂ)*(sum6 x y:ℂ)/(2:ℂ) := by
    rw [signs6_spec,sum6]
    norm_num
  apply coreFromAggregates hn ho hd signs6 t W num den L 2 hden hL (by decide)
    diff6 sum6 hKD hKS hs hf hW hLsum
  · intro v hv
    have hpos := Nat.pos_of_mem_divisors hv
    letI : NeZero v := ⟨hpos.ne'⟩
    have he := hD v hv
    rw [fastDiff6Total,dif_pos hpos,fastDiff6_eq v (Nat.dvd_of_mem_divisors hv)] at he
    rw [aggregate_mul]
    linarith
  · intro v hv
    have hpos := Nat.pos_of_mem_divisors hv
    letI : NeZero v := ⟨hpos.ne'⟩
    have he := hS v hv
    rw [fastSum6Total,dif_pos hpos,fastSum6_eq v (Nat.dvd_of_mem_divisors hv)] at he
    omega
  · intro r
    simp only [Fintype.card_fin,Nat.cast_ofNat]
    linarith [hmarg r]

#print axioms coreFromAggregates
#print axioms signs6_spec
#print axioms sixthCore
end CyclePilotCoreMargin
