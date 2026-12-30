import CyclePilotCoreScalarCertificate

/-! Scalar-grid certificate with no distinguished moment. The trivial modulus 1
only describes the requested-power set; the actual grid remains Q. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate AddChar
open scoped ComplexConjugate
variable {N Q : ℕ} [NeZero N] [NeZero Q]
variable {J C : Type} [Fintype J] [Fintype C] [Nonempty C]
def unmarkedFromAggregates (hn : 1<N) (ho : Odd N)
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
    :
    CoreMarginLaw N (TwirlIndex N J C) ((num:ℝ)/(den:ℝ)) 1 where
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
  distinguished := by intro k hk; exact (hk (one_dvd k)).elim


def unmarkedSixthCore (hn : 1<N) (ho : Odd N)
    (t : J→ZMod N→ZMod 6) (W : J→ℤ)
    (num den L : ℤ) (hden : 0<den) (hL : 0<L)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a p,p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hW : ∀ a,0≤W a) (hLsum : ∑ a,W a=L)
    (hD : ∀ v∈N.divisors,den*fastDiff6Total v t W =
      2*aggregate v (scaledTarget (N:=N) num den L 2))
    (hS : ∀ v∈N.divisors,fastSum6Total v t W=0)
    :
    CoreMarginLaw N (TwirlIndex N J (Fin 2)) ((num:ℝ)/(den:ℝ)) 1 := by
  have hKD (x y : ZMod 6) : (∑ c : Fin 2,ZMod.stdAddChar (signs6 c*(x-y))) =
      (Fintype.card (Fin 2):ℂ)*(diff6 x y:ℂ)/(2:ℂ) := by
    rw [signs6_spec,diff6]
    norm_num
  have hKS (x y : ZMod 6) : (∑ c : Fin 2,ZMod.stdAddChar (signs6 c*(x+y))) =
      (Fintype.card (Fin 2):ℂ)*(sum6 x y:ℂ)/(2:ℂ) := by
    rw [signs6_spec,sum6]
    norm_num
  apply unmarkedFromAggregates hn ho signs6 t W num den L 2 hden hL (by decide)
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

def unmarkedScalarCore (hn : 1<N) (ho : Odd N) (hQ : 1<Q)
    (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (num den L : ℤ) (hden : 0<den) (hL : 0<L)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a p,p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hW : ∀ a,0≤W a) (hLsum : ∑ a,W a=L)
    (hD : ∀ v∈N.divisors,den*scalarFastTotal v id t W =
      aggregate v (scaledTarget (N:=N) num den L ((Q:ℤ)-1)))
    (hS : ∀ v∈N.divisors,scalarFastTotal v Neg.neg t W=0)
    :
    CoreMarginLaw N (TwirlIndex N J (NonzeroScalar Q)) ((num:ℝ)/(den:ℝ)) 1 := by
  have hn1 : (1:ZMod Q)≠0 := by
    intro h
    have h' : Q∣1 := (ZMod.natCast_eq_zero_iff 1 Q).mp (by simpa using h)
    have := Nat.dvd_one.mp h'
    omega
  letI : Nonempty (NonzeroScalar Q) := ⟨⟨1,hn1⟩⟩
  have hscale : 0<(Q:ℤ)-1 := by omega
  have hKD (x y : ZMod Q) :
      (∑ c : NonzeroScalar Q,ZMod.stdAddChar (scalarCoeff c*(x-y))) =
      (Fintype.card (NonzeroScalar Q):ℂ)*(scalarKernel id x y:ℂ)/
        (((Q:ℤ)-1:ℤ):ℂ) := by
    rw [scalar_spec hQ]
    simp [scalarKernel,sub_eq_zero]
  have hKS (x y : ZMod Q) :
      (∑ c : NonzeroScalar Q,ZMod.stdAddChar (scalarCoeff c*(x+y))) =
      (Fintype.card (NonzeroScalar Q):ℂ)*(scalarKernel Neg.neg x y:ℂ)/
        (((Q:ℤ)-1:ℤ):ℂ) := by
    rw [scalar_spec hQ]
    have he : x+y=0 ↔ x= -y := by constructor <;> intro h <;> linear_combination h
    simp [scalarKernel,he]
  apply unmarkedFromAggregates hn ho scalarCoeff t W num den L ((Q:ℤ)-1) hden hL hscale
    (scalarKernel id) (scalarKernel Neg.neg) hKD hKS hs hf hW hLsum
  · intro v hv
    have hpos := Nat.pos_of_mem_divisors hv
    letI : NeZero v := ⟨hpos.ne'⟩
    have he := hD v hv
    rw [scalarFastTotal,dite_eq_left hpos,scalarFast_eq v (Nat.dvd_of_mem_divisors hv)] at he
    rwa [aggregate_mul]
  · intro v hv
    have hpos := Nat.pos_of_mem_divisors hv
    letI : NeZero v := ⟨hpos.ne'⟩
    have he := hS v hv
    rwa [scalarFastTotal,dite_eq_left hpos,scalarFast_eq v (Nat.dvd_of_mem_divisors hv)] at he


#print axioms unmarkedFromAggregates
#print axioms unmarkedSixthCore
#print axioms unmarkedScalarCore
end CyclePilotCoreMargin
