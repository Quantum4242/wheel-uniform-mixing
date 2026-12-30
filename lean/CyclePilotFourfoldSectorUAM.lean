import CyclePilotFourfoldPowerPhysicalFibres
import CyclePilotProductCharacters

/-! Physical fourfold UAM from odd-part signed sector labels and
finite character orthogonality, followed by the concrete prime-power
instantiation of all label and probability obligations. -/
noncomputable section
namespace CyclePilotFourfoldSectorUAM
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation
open CyclePilotCharacterWindow CyclePilotCorrelatedCycle CyclePilotCorrelatedCategories
open CyclePilotFourfoldPrimeUAM

theorem finiteUniform_fourfold_sector {m : ℕ} [NeZero m] [NeZero (4*m)]
    (hm : 3≤m) (ho : Odd m)
    {G H I J : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype J]
    (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (χ : I→AddChar G Circle) (ψ : J→AddChar H Circle)
    (hχ : ∀ x : G,x≠0 → ∑ u : I,ch (χ u) x=-1)
    (hψ : ∀ x : H,x≠0 → ∑ u : J,ch (ψ u) x=-1)
    (F : ZMod m→G) (S : ZMod m→H)
    (hFr : ∀ c,F (-c)=F c) (hSr : ∀ c,S (-c)=-S c)
    (hF0 : ∀ c,F c≠0) (hS0 : ∀ c,S c=0 ↔ c=0)
    (hFi : ∀ c d : ZMod m,∀ a b : ℤ,(a=1 ∨ a=-1) → (b=1 ∨ b=-1) →
        a • F c=b • F d → a=b ∧ (c=d ∨ c=-d))
    (hSi : Function.Injective S)
    (hFf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ c : ZMod m,
      ∑ l : Fin p,F (c+((4*(m/p)*l.val:ℕ):ZMod m))=0)
    (hSf : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ c : ZMod m,
      ∑ l : Fin p,S (c+((4*(m/p)*l.val:ℕ):ZMod m))=0)
    (hpos : ∀ s t,0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1)
      (within (2*m)) (cross (2*m)) s t) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (4*m),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (4*m : ℕ) := by
  obtain ⟨t,rfl⟩ := ho
  let g := CyclePilotFourfoldSectorTags.label F S
  exact finiteUniform_correlated_order (n:=4*(2*t+1)) (m:=2*(2*t+1)) (by ring) (by omega) ⟨2*t+1,by ring⟩
    hI hJ χ ψ hχ hψ g
    (CyclePilotFourfoldSectorTags.label_sound F S hFr hSr hF0 hS0 hFf hSf)
    (CyclePilotFourfoldSectorTags.label_sector F S)
    (CyclePilotFourfoldSectorTags.label_zero F S hF0 hS0)
    (CyclePilotFourfoldSectorTags.label_same_parity F S hFi hSi hSr) hpos

open CyclePilotFourfoldPowerTags CyclePilotFourfoldTopDigit
variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)

theorem fourfold_power_mass (hp : Nat.Prime p) (hk : 0<k) (s t : Bool) :
    0<mass ((q*K:ℕ):ℝ) ((m:ℕ):ℝ) (within (2*m)) (cross (2*m)) s t := by
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hq : 3≤q := hp3.trans (Nat.le_self_pow (by omega) _)
  have hm : 3≤m := hp3.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨hK,hK'⟩ := modulus_bound h hp
  have hm0 : 0<m := by positivity
  have hKq : 2≤q*K := hK.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsize : q*K<2*m-1 := by
    have h' := Nat.mul_le_mul_left q hK'
    rw [Nat.mul_sub_left_distrib, Nat.mul_one] at h'
    have h'':q*(2*p)=2*m := by ring
    omega
  have hmR : (3:ℝ)≤((m:ℕ):ℝ) := by exact_mod_cast hm
  have hKR : (2:ℝ)≤((q*K:ℕ):ℝ) := by exact_mod_cast hKq
  have hs : ((q*K:ℕ):ℝ)<2*((m:ℕ):ℝ)-1 := by
    have hh : (((q*K:ℕ):ℝ)+1)<2*((m:ℕ):ℝ) := by exact_mod_cast (by omega : q*K+1<2*m)
    linarith
  have hc : within (2*m)=-1/(2*((m:ℕ):ℝ)-1) := by simp only [within,Nat.cast_mul,Nat.cast_ofNat]
  have hd : cross (2*m)=1/((2*((m:ℕ):ℝ)-1)*(((m:ℕ):ℝ)-1)) := by
    simp only [cross,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [show 2*((m:ℕ):ℝ)-1≠0 by linarith,show 2*((m:ℕ):ℝ)-2≠0 by linarith,show ((m:ℕ):ℝ)-1≠0 by linarith]
    <;> ring
  rw [hc,hd]
  exact fourfold_mass_pos _ _ (by linarith) (by linarith) hs s t

/-- Concrete higher-prime-power label instantiation. The only remaining
premises are the two finite character orthogonality tables and their sizes. -/
theorem finiteUniform_fourfold_power_of_characters (hp : Nat.Prime p) (hk : 0<k)
    {I J : Type*} [Fintype I] [Fintype J]
    (hIc : Fintype.card I+1=q*K) (hJc : Fintype.card J+1=m)
    (χ : I→AddChar (A×ZMod K) Circle) (ψ : J→AddChar (A×ZMod p) Circle)
    (hχ : ∀ x : A×ZMod K,x≠0 → ∑ u : I,ch (χ u) x=-1)
    (hψ : ∀ x : A×ZMod p,x≠0 → ∑ u : J,ch (ψ u) x=-1) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (4*m),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (4*m : ℕ) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hq : 3≤q := hp3.trans (Nat.le_self_pow (by omega) _)
  have hm : 3≤m := hp3.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨hK,hK'⟩ := modulus_bound h hp
  have hKq : 2≤q*K := hK.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hI : 0<Fintype.card I := by omega
  have hJ : 0<Fintype.card J := by omega
  have hpos (s t : Bool) : 0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1)
      (within (2*m)) (cross (2*m)) s t := by
    have hi := congrArg (fun n : ℕ => (n:ℝ)) hIc
    have hj := congrArg (fun n : ℕ => (n:ℝ)) hJc
    rw [Nat.cast_add,Nat.cast_one] at hi hj
    rw [hi,hj]
    exact fourfold_power_mass hp hk s t
  exact finiteUniform_fourfold_sector hm m_odd hI hJ χ ψ hχ hψ
    cosineTag sineTag cosineTag_reflect sineTag_reflect cosineTag_nonzero sineTag_zero_iff
    cosineTag_signed_inj sineTag_injective (cosineTag_physical_fibre hp) (sineTag_physical_fibre hp) hpos

open CyclePilotProductCharacters

/-- Final unconditional higher-power family, with actual product group
characters and exact cardinalities. -/
theorem finiteUniform_fourfold_power (hp : Nat.Prime p) (hk : 0<k) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (4*m),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (4*m : ℕ) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  obtain ⟨hK,hK'⟩ := modulus_bound h hp
  letI : NeZero K := ⟨by omega⟩
  let χA : A→AddChar A Circle := piChar (N:=fun _ : Fin k => p)
  let χG : (A×ZMod K)→AddChar (A×ZMod K) Circle := prodChar χA (cyclicChar K)
  let χH : (A×ZMod p)→AddChar (A×ZMod p) Circle := prodChar χA (cyclicChar p)
  have hsymA : ∀ a x : A,χA a x=χA x a := piChar_sym
  have hsepA : ∀ x : A,x≠0 → ∃ a,χA a x≠1 := piChar_sep
  have hsymG := prodChar_sym χA (cyclicChar K) hsymA (cyclicChar_sym K)
  have hsymH := prodChar_sym χA (cyclicChar p) hsymA (cyclicChar_sym p)
  have hsepG := prodChar_sep χA (cyclicChar K) hsymA (cyclicChar_sym K) hsepA (cyclicChar_sep K)
  have hsepH := prodChar_sep χA (cyclicChar p) hsymA (cyclicChar_sym p) hsepA (cyclicChar_sep p)
  let I := {a : A×ZMod K // a≠0}
  let J := {a : A×ZMod p // a≠0}
  have hA : Fintype.card A=q := by simp [Fintype.card_fun,ZMod.card]
  have hG : Fintype.card (A×ZMod K)=q*K := by simp [hA,Fintype.card_prod,ZMod.card]
  have hH : Fintype.card (A×ZMod p)=m := by simp [hA,Fintype.card_prod,ZMod.card]
  have hIc : Fintype.card I+1=q*K := by
    rw [← hG]
    have hpos : 0<Fintype.card (A×ZMod K) := Fintype.card_pos
    simp [I,Fintype.card_subtype_compl]
    omega
  have hJc : Fintype.card J+1=m := by
    rw [← hH]
    have hpos : 0<Fintype.card (A×ZMod p) := Fintype.card_pos
    simp [J,Fintype.card_subtype_compl]
    omega
  exact finiteUniform_fourfold_power_of_characters hp hk hIc hJc
    (fun a:I => χG a.val) (fun a:J => χH a.val)
    (nonzero_sum χG hsymG hsepG) (nonzero_sum χH hsymH hsepH)

#print axioms finiteUniform_fourfold_power
#print axioms finiteUniform_fourfold_sector
#print axioms fourfold_power_mass
#print axioms finiteUniform_fourfold_power_of_characters
end CyclePilotFourfoldSectorUAM
