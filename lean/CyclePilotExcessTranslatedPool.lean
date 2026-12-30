import CyclePilotExcessMarkedPool
import CyclePilotExcessPoolTranslation

/-! Independently translate every block by a uniform root index.
The simple two-coordinate collision count then gives constant off-block
coherence, with no dependence on the displacement or block labels. -/
noncomputable section
namespace CyclePilotExcessPool
open scoped BigOperators ComplexConjugate
open Finset CyclePilotPrimeIntroCRT
variable {N R : ℕ} [NeZero N] [NeZero R]
variable {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J]

structure Translated (N : ℕ) [NeZero N] (B J : Type*) [DecidableEq B] [Fintype J] (γ : ℂ) where
  weight : J→ℝ
  phase : J→B→ZMod N→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  harmonic : ∀ a b,Harmonic (fun i=>Additive.ofMul (phase a b i))
  first : ∀ b i,∑ a,(weight a:ℂ)*(phase a b i:ℂ)=0
  ordinary : ∀ b c i j,∑ a,(weight a:ℂ)*(phase a b i:ℂ)*conj (phase a c j:ℂ)=
    if b=c then (if i=j then 1 else 0) else γ/(N:ℂ)
  anomalous : ∀ b c i j,∑ a,(weight a:ℂ)*(phase a b i:ℂ)*(phase a c j:ℂ)=0

theorem average_swap {I U : Type*} [Fintype I] [Fintype U] (q : I→ℝ) (f : I→U→ℂ) :
    ∑ x : I×U,(q x.1/(Fintype.card U:ℝ):ℝ)*f x.1 x.2 =
      (∑ u : U,∑ i : I,(q i:ℂ)*f i u)/(Fintype.card U:ℂ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [Complex.ofReal_div,div_eq_mul_inv]
  calc
    _ = ∑ u : U,∑ i : I,((q i:ℂ)*f i u)*(Fintype.card U:ℂ)⁻¹ := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro i _
      push_cast; ring
    _ = _ := by simp_rw [←sum_mul]

def translate {γ : ℂ} (P : Pool N B J γ) : Translated N B (J×(B→ZMod N)) γ := by
  classical
  let U := B→ZMod N
  have hU : (Fintype.card U:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hUC : (Fintype.card U:ℂ)≠0 := by exact_mod_cast hU
  let W (x : J×U) := P.weight x.1/(Fintype.card U:ℝ)
  let Z (x : J×U) (b : B) (i : ZMod N) := P.phase x.1 b (i+x.2 b)
  refine {
    weight:=W,phase:=Z,
    nonneg:=fun x=>div_nonneg (P.nonneg _) (by positivity),
    mass:=?_,harmonic:=?_,first:=?_,ordinary:=?_,anomalous:=?_
  }
  · rw [Fintype.sum_prod_type]
    change ∑ a : J,∑ u : U,P.weight a/(Fintype.card U:ℝ)=1
    simp only [sum_const,card_univ,nsmul_eq_mul]
    calc
      _ = ∑ a : J,P.weight a := by
        apply sum_congr rfl
        intro a _
        field_simp [hU]
      _ = 1 := P.mass
  · intro x b p hp hd i
    have he (l : Fin p) : i+(l:ℕ) • ((N/p:ℕ):ZMod N)+x.2 b =
        (i+x.2 b)+(l:ℕ) • ((N/p:ℕ):ZMod N) := by abel
    simpa only [Z,he] using P.harmonic x.1 b p hp hd (i+x.2 b)
  · intro b i
    change ∑ x : J×U,(P.weight x.1/(Fintype.card U:ℝ):ℝ)*(P.phase x.1 b (i+x.2 b):ℂ)=0
    rw [average_swap P.weight (fun a (u : U)=>(P.phase a b (i+u b):ℂ))]
    simp_rw [P.first]
    simp
  · intro b c i j
    change ∑ x : J×U,(P.weight x.1/(Fintype.card U:ℝ):ℝ)*
        (P.phase x.1 b (i+x.2 b):ℂ)*conj (P.phase x.1 c (j+x.2 c):ℂ)=_
    simp_rw [mul_assoc]
    rw [average_swap P.weight (fun a (u : U)=>(P.phase a b (i+u b):ℂ)*conj (P.phase a c (j+u c):ℂ))]
    simp only [←mul_assoc,P.ordinary]
    by_cases h:b=c
    · subst c
      simp [hUC,div_eq_mul_inv]
    · simp only [h,if_false]
      rw [translate_match_average b c h i j]
      rw [ZMod.card]
  · intro b c i j
    change ∑ x : J×U,(P.weight x.1/(Fintype.card U:ℝ):ℝ)*
        (P.phase x.1 b (i+x.2 b):ℂ)*(P.phase x.1 c (j+x.2 c):ℂ)=_
    simp_rw [mul_assoc]
    rw [average_swap P.weight (fun a (u : U)=>(P.phase a b (i+u b):ℂ)*(P.phase a c (j+u c):ℂ))]
    simp only [←mul_assoc,P.anomalous]
    simp

#print axioms average_swap
#print axioms translate
end CyclePilotExcessPool
