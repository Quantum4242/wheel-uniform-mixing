import CyclePilotFourfoldPrimeSound
import CyclePilotCorrelatedCycle
import CyclePilotDoublePrimePowerPhase

/-! Exact physical finite-time UAM on C_(4p), every prime p>=7. -/
noncomputable section
namespace CyclePilotFourfoldPrimeUAM
open scoped BigOperators
open Finset AddChar CyclePilotFourier CyclePilotCorrelation
open CyclePilotCharacterWindow CyclePilotPrimePowerCharacterUAM CyclePilotDoublePrimePowerPhase
open CyclePilotCorrelatedCycle CyclePilotCorrelatedCategories CyclePilotCorrelatedAbstractCharacters
open CyclePilotFourfoldCosine CyclePilotFourfoldPrimeLabels

/-- Dependent-order transport for the generic correlated-parity criterion. -/
theorem finiteUniform_correlated_order {n m : ℕ} [NeZero n]
    (hn : n=2*m) (hm : 4≤m) (hme : Even m)
    {G H I J : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype J]
    (hI : 0<Fintype.card I) (hJ : 0<Fintype.card J)
    (χ : I → AddChar G Circle) (ψ : J → AddChar H Circle)
    (hχ : ∀ x : G,x≠0 → ∑ u : I,ch (χ u) x = -1)
    (hψ : ∀ x : H,x≠0 → ∑ u : J,ch (ψ u) x = -1)
    (g : ZMod n → G × H)
    (hs : sound (fun x : ZMod n => lam x) g)
    (hsep : ∀ x, if x.val%2=0 then (g x).2=0 else (g x).1=0)
    (hzero : ∀ x, g x=0 ↔ lam x=0)
    (hinj : ∀ x y, x.val%2=y.val%2 → g x=g y → lam x=lam y)
    (hpos : ∀ s t, 0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1) (within m) (cross m) s t) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod n,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / n := by
  subst n
  exact finiteUniform_correlated hm hme hI hJ χ ψ hχ hψ g hs hsep hzero hinj hpos

theorem finiteUniform_fourfold_prime (h : ℕ) (hp : Nat.Prime (2*h+1)) (h7 : 7≤2*h+1) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0 < t) ∧
      (∀ t ∈ T, 0 ≤ w t) ∧ (T.map w).sum = 1 ∧
      ∀ i j : ZMod (4*(2*h+1)),
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum =
          1 / (4*(2*h+1) : ℕ) := by
  classical
  let p := 2*h+1
  let K := topSize h
  have hh : 3≤h := by omega
  have h6 : h%2=0 → 6≤h := by
    intro he
    by_contra! hlt
    have h4 : h=4 := by omega
    rw [h4] at hp
    exact (by decide : ¬Nat.Prime 9) hp
  have hK := topSize_bound h hh h6
  have hp7 : 7≤p := h7
  have hK₂ : 2≤K := hK.1
  have hKs : K<2*p-1 := hK.2
  letI : NeZero K := ⟨by omega⟩
  letI : NeZero p := ⟨by omega⟩
  let I := {s : ZMod K // s≠0}
  let J := {s : ZMod p // s≠0}
  have hIc : Fintype.card I=K-1 := nontrivial_card
  have hJc : Fintype.card J=p-1 := nontrivial_card
  have hI : 0<Fintype.card I := by rw [hIc]; omega
  have hJ : 0<Fintype.card J := by rw [hJc]; omega
  let χ : I→AddChar (ZMod K) Circle := fun s => scaledCircle s.val
  let ψ : J→AddChar (ZMod p) Circle := fun s => scaledCircle s.val
  have hχ (x : ZMod K) (hx : x≠0) : ∑ u : I,ch (χ u) x = -1 :=
    nontrivial_ch_sum x hx
  have hψ (x : ZMod p) (hx : x≠0) : ∑ u : J,ch (ψ u) x = -1 :=
    nontrivial_ch_sum x hx
  have hpR : (7:ℝ)≤p := by exact_mod_cast hp7
  have hKR : (2:ℝ)≤K := by exact_mod_cast hK₂
  have hKsR : (K:ℝ)<2*(p:ℝ)-1 := by
    have h : (K:ℝ)+1<2*(p:ℝ) := by exact_mod_cast (show K+1<2*p by omega)
    linarith
  have hc : within (2*p)=-1/(2*(p:ℝ)-1) := by simp [within,Nat.cast_mul]
  have hd : cross (2*p)=1/((2*(p:ℝ)-1)*((p:ℝ)-1)) := by
    simp [cross,Nat.cast_mul]
    field_simp [show 2*(p:ℝ)-1≠0 by linarith,show 2*(p:ℝ)-2≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
    <;> ring
  have hIR : (Fintype.card I:ℝ)+1=K := by rw [hIc,Nat.cast_sub (by omega : 1≤K)]; norm_num
  have hJR : (Fintype.card J:ℝ)+1=p := by rw [hJc,Nat.cast_sub (by omega : 1≤p)]; norm_num
  have hpos (s t : Bool) :
      0<mass ((Fintype.card I:ℝ)+1) ((Fintype.card J:ℝ)+1) (within (2*p)) (cross (2*p)) s t := by
    rw [hIR,hJR,hc,hd]
    exact fourfold_mass_pos _ _ (by linarith) (by linarith) hKsR s t
  exact finiteUniform_correlated_order (n:=4*p) (m:=2*p) (by ring) (by omega) ⟨p,by ring⟩
    hI hJ χ ψ hχ hψ label (label_sound hp h7) label_sector label_zero_iff label_same_parity hpos

#print axioms finiteUniform_correlated_order
#print axioms finiteUniform_fourfold_prime
end CyclePilotFourfoldPrimeUAM
