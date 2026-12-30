import CyclePilotCoreSixthBucket
import CyclePilotPhaseCriterion
import CyclePilotProductCharacters

noncomputable section
set_option maxHeartbeats 1000000
namespace CyclePilotCoreMargin
open Finset CyclePilotSixthCertificate CyclePilotProjection CyclePilotAxis
open CyclePilotPhaseCriterion CyclePilotOddGapCount AddChar
open scoped ComplexConjugate
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- A finite complex phase law at the true odd-cycle spectrum, before
the later negative-margin induction or Haar interpolation. -/
structure CoreMarginLaw (N : ℕ) [NeZero N] (J : Type) [Fintype J] (δ : ℝ) (q : ℕ) where
  weight : J→ℝ
  phase : J→ZMod N→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  legal : ∀ a,CyclePilotPhaseCriterion.legal (fun j : ZMod N=>CyclePilotCorrelation.lam j) (phase a)
  reflect : ∀ a j,phase a (-j)=phase a j
  difference : ∀ h : ZMod N,h≠0 →
    (∑ a,(weight a:ℂ)*∑ j,(phase a (j+h):ℂ)*conj (phase a j:ℂ))=-(δ:ℂ)
  anomalous : ∀ h : ZMod N,
    (∑ a,(weight a:ℂ)*∑ j,(phase a (j+h):ℂ)*(phase a j:ℂ))=0
  distinguished : ∀ k : ℤ, ¬(q:ℤ)∣k →
    (∑ a,(weight a:ℂ)*((phase a ((N/3:ℕ):ZMod N)^k : Circle):ℂ))=0

theorem char_sum {I : Type*} (s : Finset I) (g : I→ZMod Q) :
    ZMod.toCircle (∑ i∈s,g i)=∏ i∈s,ZMod.toCircle (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,map_add_eq_mul,ih]

theorem tags_legal (hn : 1<N) (ho : Odd N) (f : ZMod N→ZMod Q)
    (hs : ∀ j,f (-j)=f j)
    (hf : ∀ p : ℕ,p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,f (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    legal (fun j : ZMod N=>CyclePilotCorrelation.lam j) (fun j=>ZMod.toCircle (f j)) := by
  intro v hv
  have hzero : ∀ j : ZMod N,CyclePilotFourier.eigenvalue j=0 → f j=0 :=
    fun j hj => False.elim (odd_eigenvalue_ne_zero ho j hj)
  have hrel : (∑ j,(v j:ℂ)*CyclePilotFourier.eigenvalue j)=0 := by
    simp_rw [CyclePilotCorrelation.eigenvalue_real]
    exact_mod_cast hv
  have hp : pair v f=0 := real_relation_all_orders hn v f hrel hs hf hzero
  change (∑ j,v j • f j)=0 at hp
  simp_rw [← map_zsmul_eq_zpow,← char_sum]
  rw [hp,map_zero_eq_one]

/-- Unit-index multiplication fixes the reflection pair carrying the
actual eigenvalue −1, namely ±N/3 whenever 3 divides N. -/
theorem unit_third (hd : 3∣N) (u : UnitIndex N) :
    (u:ZMod N)*((N/3:ℕ):ZMod N)=((N/3:ℕ):ZMod N) ∨
      (u:ZMod N)*((N/3:ℕ):ZMod N)= -((N/3:ℕ):ZMod N) := by
  have hc : ¬3∣(u:ZMod N).val :=
    Nat.prime_three.coprime_iff_not_dvd.mp ((ZMod.val_coe_unit_coprime u).symm.coprime_dvd_left hd)
  have hm : (u:ZMod N).val % 3=1 ∨ (u:ZMod N).val % 3=2 := by
    have hh := Nat.mod_lt (u:ZMod N).val (by decide : 0<3)
    have hn : (u:ZMod N).val % 3≠0 := fun h=>hc (Nat.dvd_of_mod_eq_zero h)
    omega
  have hv : (u:ZMod N)=(((u:ZMod N).val%3:ℕ):ZMod N)+3*(((u:ZMod N).val/3:ℕ):ZMod N) := by
    have h := congrArg (fun k : ℕ=>(k:ZMod N)) (Nat.mod_add_div (u:ZMod N).val 3)
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    exact h.symm
  have h3 : (3:ZMod N)*((N/3:ℕ):ZMod N)=0 := by
    rw [← Nat.cast_ofNat,← Nat.cast_mul,Nat.mul_div_cancel' hd,ZMod.natCast_self]
  have he : (u:ZMod N)*((N/3:ℕ):ZMod N)=
      (((u:ZMod N).val%3:ℕ):ZMod N)*((N/3:ℕ):ZMod N) := by
    conv_lhs => rw [hv]
    calc
      _ = (((u:ZMod N).val%3:ℕ):ZMod N)*((N/3:ℕ):ZMod N) +
          (((u:ZMod N).val/3:ℕ):ZMod N)*(3*((N/3:ℕ):ZMod N)) := by ring
      _ = _ := by rw [h3,mul_zero,add_zero]
  rcases hm with h|h
  · exact Or.inl (by rw [he,h,Nat.cast_one,one_mul])
  · right
    rw [he,h,Nat.cast_ofNat]
    linear_combination h3

variable {J C : Type} [Fintype J] [Fintype C]

abbrev TwirlIndex (N : ℕ) (J C : Type) := J×UnitIndex N×C

def twirlTag (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (a : TwirlIndex N J C) (j : ZMod N) : ZMod Q :=
  s a.2.2*t a.1 ((a.2.1:ZMod N)*j)

def twirlPhase (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (a : TwirlIndex N J C) (j : ZMod N) : Circle :=
  ZMod.toCircle (twirlTag s t a j)

def twirlWeight (W : J→ℤ) (L : ℤ) (a : TwirlIndex N J C) : ℝ :=
  (W a.1:ℝ)/((L:ℝ)*Fintype.card (UnitIndex N)*Fintype.card C)

theorem twirl_legal (hn : 1<N) (ho : Odd N)
    (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a p, p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (a : TwirlIndex N J C) : legal (fun j : ZMod N=>CyclePilotCorrelation.lam j) (twirlPhase s t a) := by
  apply tags_legal hn ho (twirlTag s t a)
  · intro j
    simp [twirlTag,mul_neg,hs]
  · intro p hp hd j
    unfold twirlTag
    rw [← mul_sum,unit_fibre_zero (t a.1) (hf a.1) a.2.1 p hp hd j,mul_zero]

theorem twirl_reflect (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (hs : ∀ a j,t a (-j)=t a j) (a : TwirlIndex N J C) (j : ZMod N) :
    twirlPhase s t a (-j)=twirlPhase s t a j := by
  simp [twirlPhase,twirlTag,mul_neg,hs]

theorem twirl_third (hd : 3∣N) (s : C→ZMod Q) (t : J→ZMod N→ZMod Q)
    (hs : ∀ a j,t a (-j)=t a j) (a : TwirlIndex N J C) :
    twirlTag s t a ((N/3:ℕ):ZMod N)=s a.2.2*t a.1 ((N/3:ℕ):ZMod N) := by
  unfold twirlTag
  rcases unit_third hd a.2.1 with h|h
  · rw [h]
  · rw [h,hs]

theorem twirl_weight_nonneg (W : J→ℤ) (L : ℤ) (hL : 0<L)
    (hW : ∀ a,0≤W a) (a : TwirlIndex N J C) : 0≤twirlWeight W L a := by
  unfold twirlWeight
  have h : (0:ℝ)≤W a.1 := by exact_mod_cast hW a.1
  have h' : (0:ℝ)<L := by exact_mod_cast hL
  positivity

theorem twirl_weight_mass [Nonempty C] (W : J→ℤ) (L : ℤ) (hL : 0<L)
    (hsum : ∑ a,W a=L) : ∑ a : TwirlIndex N J C,twirlWeight W L a=1 := by
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hsum' : ∑ a,(W a:ℝ)=L := by exact_mod_cast hsum
  have hU : (0:ℝ)<Fintype.card (UnitIndex N) := by exact_mod_cast Fintype.card_pos
  have hC : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.sum_prod_type,twirlWeight,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  rw [show (∑ a : J,(Fintype.card (UnitIndex N):ℝ)*(Fintype.card C:ℝ)*
      ((W a:ℝ)/((L:ℝ)*Fintype.card (UnitIndex N)*Fintype.card C))) =
      ∑ a,(W a:ℝ)/(L:ℝ) by
    apply sum_congr rfl
    intro a ha
    field_simp]
  rw [← sum_div,hsum',div_self hL'.ne']

theorem twirl_expectation (W : J→ℤ) (L : ℤ) (g : TwirlIndex N J C→ℂ) :
    (∑ a,(twirlWeight W L a:ℂ)*g a)=
      (∑ a : J,∑ u : UnitIndex N,∑ c : C,(W a:ℂ)*g (a,u,c))/
        ((L:ℂ)*Fintype.card (UnitIndex N)*Fintype.card C) := by
  simp only [Fintype.sum_prod_type,twirlWeight,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_natCast,Finset.sum_div,div_mul_eq_mul_div]

#print axioms tags_legal
#print axioms unit_third
#print axioms twirl_legal
#print axioms twirl_third
#print axioms twirl_weight_mass
#print axioms twirl_expectation
end CyclePilotCoreMargin
