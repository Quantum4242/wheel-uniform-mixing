import WheelPuncturedPrimeBlend
import CyclePilotCorePrimeStep

/-! Adjacent odd exceptional sets, with their finite output atoms
reindexed uniformly. This packages the exact physical recurrence
independently of which finite negative-phase construction supplies B. -/
noncomputable section
namespace WheelPuncturedPrimeStep
open scoped BigOperators ComplexConjugate
open Finset CyclePilotCoreExceptionMixture WheelPuncturedPrimeBlend
open CyclePilotCoreFiniteRetarget WheelPuncturedRows CyclePilotPrimeIntroCRT
open WheelPuncturedPositive CyclePilotExceptionLayoutConcrete
open CyclePilotExceptionAverage CyclePilotExceptionOverlap

variable {A : Type} [Fintype A]

theorem mean_formula (p ρ e E : ℝ) (he : e≤ρ) (hE : ρ≤E) (hgap : e<E) (hp : E<p) :
    fraction p ρ e E*e+(1-fraction p ρ e E)*E=(ρ*p-e*E)/(p-e-E+ρ) := by
  have hd := denominator_pos p ρ e E he hE hgap hp
  have he' : p-e-E+ρ≠0 := by linarith
  unfold fraction
  field_simp [ne_of_gt hd,he']
  ring

theorem adjacent_punctured_step {m : ℕ} [NeZero m] [NeZero (2*m)] (h k : ℕ)
    [NeZero (2*h+1)] [NeZero (m*(2*h+1))] [Fact (Nat.Prime (2*h+1))]
    (hm : 1<m) (ho : Odd m) (hc : m.Coprime (2*h+1))
    (hk : 1≤k) (hkh : k+1<h)
    (ρ : ℝ) (hlo : (2*k+1:ℝ)≤ρ) (hhi : ρ≤(2*k+3:ℝ))
    (hstrict : ρ<(2*h+1:ℝ)-(ρ*(2*h+1)-(2*k+1)*(2*k+3))/
         ((2*h+1)-(2*k+1)-(2*k+3)+ρ))
    {P0 : Finset ℤ}
    (L : FiniteMarginLaw m A (1/ρ) P0)
    (hpow : 3∣m → k=1 → ((2*(h-k):ℕ):ℤ)∈P0)
    (hp11 : 11≤2*h+1) :
    let p : ℝ := 2*h+1
    let μ := (ρ*p-(2*k+1)*(2*k+3))/(p-(2*k+1)-(2*k+3)+ρ)
    let r := p-μ
    let c := r/ρ-1
    let α := ((m-1:ℝ)*p-1)/(p-1)
    let H := r*(p-ρ-1)/(p-1)*(m+1/ρ)
    ∃ (J:Type) (_:Fintype J),Nonempty (WheelPuncturedLaw.Law (m*(2*h+1)) J (c*α/(α+H))) := by
  classical
  let p : ℝ := 2*h+1
  let e : ℝ := 2*k+1
  let E : ℝ := 2*k+3
  let θ := fraction p ρ e E
  let μ := θ*e+(1-θ)*E
  let r := p-μ
  have hρ : 0<ρ := by linarith [show (0:ℝ)≤k by positivity]
  have hE : E<p := by dsimp [E,p]; exact_mod_cast (show 2*k+3<2*h+1 by omega)
  have hgap : e<E := by dsimp [e,E]; linarith
  have hpp : 1<p := by dsimp [p]; exact_mod_cast (show 1<2*h+1 by omega)
  have hmR : (2:ℝ)≤m := by exact_mod_cast (show 2≤m by omega)
  have hEP : E+1<p := by dsimp [E,p]; exact_mod_cast (show 2*k+3+1<2*h+1 by omega)
  have hρp : ρ+1<p := by linarith
  have hrρ : ρ<r := by
    dsimp [r,μ,θ]
    rw [mean_formula p ρ e E hlo hhi hgap hE]
    exact hstrict
  obtain ⟨hθ,hθ1⟩ := fraction_bounds p ρ e E hlo hhi hgap hE
  have hb := weighted_balance p ρ e E hlo hhi hgap hE
  obtain ⟨hr,ha⟩ := regular_mean p ρ e E θ hb
  have hCA : (Fintype.card (Fin (h-k)×Fin 2):ℝ)=p-e := by
    simp [p,e,Nat.cast_sub (show k≤h by omega)]
    ring
  have hCB : (Fintype.card (Fin (h-(k+1))×Fin 2):ℝ)=p-E := by
    simp [p,E,Nat.cast_sub (show k+1≤h by omega)]
    ring
  let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  let : Nonempty (Fin (k+1)) := ⟨⟨0,by omega⟩⟩
  have hop : Odd (2*h+1) := ⟨h,by ring⟩
  let LA := layout h k (show k≤h by omega)
  let LB := layout h (k+1) (show k+1≤h by omega)
  have hpowA : (3∣m ∧ (∃ a : Fin k,∀ b : Fin k,b=a)) →
      ∑ a,(L.weight a:ℂ)*((L.phase a ((m/3:ℕ):ZMod m))^(Fintype.card (Fin (h-k)×Fin 2):ℤ):Circle)=0 := by
    rintro ⟨hd,a,ha⟩
    have hk1 : k=1 := by
      by_contra hne
      have ht : 1<k := by omega
      have h01 := (ha (⟨0,by omega⟩:Fin k)).trans (ha ⟨1,ht⟩).symm
      have := congrArg Fin.val h01
      simp at this
    apply L.distinguished _ 
    simpa [Fintype.card_prod,mul_comm] using hpow hd hk1
  have hpowB : (3∣m ∧ (∃ a : Fin (k+1),∀ b : Fin (k+1),b=a)) →
      ∑ a,(L.weight a:ℂ)*((L.phase a ((m/3:ℕ):ZMod m))^(Fintype.card (Fin (h-(k+1))×Fin 2):ℤ):Circle)=0 := by
    rintro ⟨hd,a,ha⟩
    have h01 := (ha (⟨0,by omega⟩:Fin (k+1))).trans (ha ⟨1,by omega⟩).symm
    have := congrArg Fin.val h01
    simp at this
  obtain ⟨nA,⟨PosA⟩⟩ := positive_punctured L hm ho hop hc LA hpowA
  obtain ⟨nB,⟨PosB⟩⟩ := positive_punctured L hm ho hop hc LB hpowB
  obtain ⟨nNeg,⟨Neg⟩⟩ := WheelPuncturedNegative.balanced_punctured hm ho hp11 hc
  have hn (x : ZMod (m*(2*h+1))) : (if (crt hc x).1=0 then -((((2*h+1:ℕ):ℝ)*((m:ℝ)-1)-1)/(((2*h+1:ℕ):ℝ)-1)) else 0)=
       if (crt hc x).1=0 then -(((m-1:ℝ)*(2*h+1)-1)/((2*h+1:ℝ)-1)) else 0 := by
    push_cast
    split_ifs <;> ring
  have hcast : ((2*h+1:ℕ):ℝ)=p := by simp [p]
  obtain ⟨W⟩ := punctured_prime_blend hc ρ _ _ θ r (by simpa [hcast] using hpp) hmR hρ hrρ
    (by simpa [hcast] using hρp) hθ hθ1
    (by rw [hCA,hCB];exact hr)
    (by rw [hCA,hCB,hcast];exact ha)
    PosA PosB (changeRows Neg (by intro x hx; split_ifs <;> ring))
  have he := mean_formula p ρ e E hlo hhi hgap hE
  dsimp [r,μ,θ] at W
  rw [he] at W
  let I := (((A×(Fin k→Fin nA×Fin 2))×Nonzero (p:=2*h+1))⊕
      ((A×(Fin (k+1)→Fin nB×Fin 2))×Nonzero (p:=2*h+1)))⊕
      (CyclePilotBalancedMoment.U (2*h+1)×CyclePilotBalancedMoment.V (2*h+1) nNeg)
  refine ⟨I,inferInstance,⟨?_⟩⟩
  simpa [p,e,E,hcast] using W

#print axioms adjacent_punctured_step
end WheelPuncturedPrimeStep
