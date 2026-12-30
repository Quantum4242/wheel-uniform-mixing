import CyclePilotCoreScalarBucket

noncomputable section
set_option maxHeartbeats 1000000
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate
variable {N Q : ℕ} [NeZero N] [NeZero Q]

abbrev NonzeroScalar (Q : ℕ) := {a : ZMod Q // a≠0}

def scalarCoeff (a : NonzeroScalar Q) : ZMod Q := a.1

theorem nonzeroScalar_card : Fintype.card (NonzeroScalar Q)=Q-1 := by
  unfold NonzeroScalar
  rw [Fintype.card_subtype_compl (fun a : ZMod Q=>a=0),Fintype.card_subtype_eq,ZMod.card]

/-- Nonzero coefficient average, entirely from finite character
orthogonality. No cosine algebraic-interval calculations. -/
theorem scalar_spec (hQ : 1<Q) (z : ZMod Q) :
    (∑ c : NonzeroScalar Q,ZMod.stdAddChar (scalarCoeff c*z)) =
      (Fintype.card (NonzeroScalar Q):ℂ)*
        (((if z=0 then (Q:ℤ) else 0)-1:ℤ):ℂ)/(((Q:ℤ)-1:ℤ):ℂ) := by
  have hq : (Q:ℤ)-1>0 := by omega
  have hn : (((Q:ℤ)-1:ℤ):ℂ)≠0 := by exact_mod_cast hq.ne'
  have hcast : (Fintype.card (NonzeroScalar Q):ℂ)=(((Q:ℤ)-1:ℤ):ℂ) := by
    rw [nonzeroScalar_card]
    exact_mod_cast (Int.ofNat_sub (by omega : 1≤Q))
  by_cases h : z=0
  · subst z
    simp only [mul_zero,AddChar.map_zero_eq_one,sum_const,card_univ,nsmul_eq_mul,mul_one,
      ite_true]
    rw [mul_div_cancel_right₀ _ hn]
  · have hh := CyclePilotProductCharacters.nonzero_sum (CyclePilotProductCharacters.cyclicChar Q)
      (CyclePilotProductCharacters.cyclicChar_sym Q) (CyclePilotProductCharacters.cyclicChar_sep Q) z h
    change (∑ c : NonzeroScalar Q,ZMod.stdAddChar (scalarCoeff c*z))= -1 at hh
    rw [hh,ite_eq_right h,hcast]
    norm_num
    push_cast at hn
    field_simp
    <;> ring

variable {J : Type} [Fintype J]
def scalarFastTotal (v : ℕ) (f : ZMod Q→ZMod Q) (t : J→ZMod N→ZMod Q) (W : J→ℤ) : ℤ :=
  if hv : 0<v then
    letI : NeZero v := ⟨hv.ne'⟩
    scalarFast v f t W
  else 0

/-- Actual complex core law from a nontrivial-scalar averaged finite
certificate (especially q=11 and q=13). The checked distinguished
marginal is explicit and not inferred from the ordinary D/S rows. -/
def scalarCore (hn : 1<N) (ho : Odd N) (hd : 3∣N) (hQ : 1<Q)
    (t : J→ZMod N→ZMod Q) (W : J→ℤ)
    (num den L : ℤ) (hden : 0<den) (hL : 0<L)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a p,p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hW : ∀ a,0≤W a) (hLsum : ∑ a,W a=L)
    (hD : ∀ v∈N.divisors,den*scalarFastTotal v id t W =
      aggregate v (scaledTarget (N:=N) num den L ((Q:ℤ)-1)))
    (hS : ∀ v∈N.divisors,scalarFastTotal v Neg.neg t W=0)
    (hmarg : ∀ r : ZMod Q,(Q:ℤ)*marginalWeight scalarCoeff t W r =
      (Fintype.card (NonzeroScalar Q):ℤ)*L) :
    CoreMarginLaw N (TwirlIndex N J (NonzeroScalar Q)) ((num:ℝ)/(den:ℝ)) Q := by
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
  apply coreFromAggregates hn ho hd scalarCoeff t W num den L ((Q:ℤ)-1) hden hL hscale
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
  · exact hmarg

#print axioms nonzeroScalar_card
#print axioms scalar_spec
#print axioms scalarCore
end CyclePilotCoreMargin
