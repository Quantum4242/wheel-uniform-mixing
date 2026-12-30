import CyclePilotRadicalArithmetic
open scoped BigOperators
namespace CyclePilotRadical
open Finset CyclePilotAxis CyclePilotFullRootLabel CyclePilotResidueBlock

def residueLaw (n : ℕ) [NeZero n] : Prop :=
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod n,
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/n

theorem residueLaw_congr {m n : ℕ} [NeZero m] [NeZero n] (h : m=n)
    (hw : residueLaw m) : residueLaw n := by
  subst n
  exact hw

/-- Actual physical mixed odd exponents lifted from the canonical radical.
All factorization arithmetic, the full-root bijection and the harmonic
unit mask are constructed automatically. -/
theorem finiteUniform_odd_radical_lift {n : ℕ} [NeZero n]
    (hn : 1<n) (ho : Odd n) (hM : 5≤excess n)
    (G : ZMod (radical n)→Coordinates (radical n))
    (hs : ∀ a, G (-a)=G a)
    (hGinj : ∀ a c, G a=G c → c=a ∨ c= -a)
    (hG : ∀ p : ℕ, Nat.Prime p → p∣radical n → ∀ a,
      ∑ l : Fin p, G (a+(l:ℕ) • ((radical n/p:ℕ):ZMod (radical n)))=0) :
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod n,
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/n := by
  classical
  letI : NeZero (excess n) := ⟨by omega⟩
  letI : NeZero (excess n*radical n) := ⟨by rw [excess_mul_radical]; exact NeZero.ne n⟩
  have hc (p : ℕ) (hp : Nat.Prime p) (hd : p∣excess n*radical n) : p∣radical n := by
    rw [excess_mul_radical] at hd
    exact radical_prime_cover (NeZero.ne n) hp hd
  have h : residueLaw (excess n*radical n) := finiteUniform_mixed_squarefree_root_lift (M:=excess n) (N:=radical n) (F:=Coordinates (radical n))
    (radical_gt_one hn) (radical_odd ho) (radical_squarefree n) (excess_odd ho) hM
    (coordinates_card (radical_squarefree n)) hc G actualH hs hGinj
    (actualH_injective (radical_odd ho) (radical_squarefree n)) hG
    (actualH_fibre_zero (radical_odd ho) (radical_squarefree n))
  change residueLaw n
  exact residueLaw_congr (excess_mul_radical n) h

/-- A fully local coordinate G certificate suffices for the mixed
exponent class, with no separate actual root-label bridge. -/
theorem finiteUniform_odd_radical_coordinate_lift {n : ℕ} [NeZero n]
    (hn : 1<n) (ho : Odd n) (hM : 5≤excess n)
    (G : Coordinates (radical n)→Coordinates (radical n))
    (hs : ∀ x, G (fun i=> -x i)=G x)
    (hGinj : ∀ x y, G x=G y → y=x ∨ y=(fun i=> -x i))
    (hG : ∀ x i, ∑ y : ZMod i.val, G (Function.update x i y)=0) :
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod n,
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/n := by
  apply finiteUniform_odd_radical_lift hn ho hM (fun a => G (primeCoordinates a))
  · intro a
    change G (axisPoint primeAxis_dvd (-a))=G (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg,hs]
  · intro a c h
    exact axis_label_reflection_injective primeAxis_dvd (radical_squarefree n) primeAxis_cover G hGinj a c h
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i => Nat.squarefree_iff_prime_squarefree.mp (radical_squarefree n) _ (primeAxis_prime i))
      G hG i a

#print axioms finiteUniform_odd_radical_lift
#print axioms finiteUniform_odd_radical_coordinate_lift
end CyclePilotRadical

