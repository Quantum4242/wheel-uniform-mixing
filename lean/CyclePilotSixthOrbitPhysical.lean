import CyclePilotSixthOrbitLabels

/-! Exact finite physical unit-orbit averaged sixth-root certificate.
The existing checked integer certificate is used unchanged: expand the
label into a coordinate for each seed atom and each unit, and select
that coordinate with a one-hot phase character. -/
namespace CyclePilotSixthCertificate
open Finset
variable {N d : ℕ} [NeZero N] {J : Type*} [Fintype J]

def baseRow (t : J → ZMod N → ZMod 6) (W : J → ℤ) (D : ℤ) (h : ZMod N) : ℤ :=
  (∑ a,W a * atomRow (t a) h) + D*zeroCount h

def expandTag (e : J × UnitIndex N ≃ Fin d) (t : J → ZMod N → ZMod 6)
    (x : ZMod N) (i : Fin d) : ZMod 6 :=
  t (e.symm i).1 (((e.symm i).2 : ZMod N)*x)

def expandPhase (e : J × UnitIndex N ≃ Fin d) (a : J × UnitIndex N) (i : Fin d) : ZMod 6 :=
  if i=e a then 1 else 0

omit [NeZero N] [Fintype J] in
theorem dot_expand (e : J × UnitIndex N ≃ Fin d) (t : J → ZMod N → ZMod 6)
    (a : J × UnitIndex N) (x y : ZMod N) :
    dot (expandPhase e a) (expandTag e t x-expandTag e t y) =
      t a.1 ((a.2:ZMod N)*x)-t a.1 ((a.2:ZMod N)*y) := by
  classical
  unfold dot
  rw [sum_eq_single (e a)]
  · simp [expandPhase,expandTag]
  · intro i hi hne
    simp [expandPhase,hne]
  · simp

/-- The expanded physical integer row is exactly the unnormalized
unit sum of the original seed integer row. -/
theorem expanded_row_eq_orbitSum (e : J × UnitIndex N ≃ Fin d)
    (t : J → ZMod N → ZMod 6) (W : J → ℤ) (D : ℤ) (h : ZMod N) :
    row (expandTag e t) (expandPhase e) (fun a => W a.1)
      (D * (Fintype.card (UnitIndex N):ℤ)) h = orbitSum (baseRow t W D) h := by
  classical
  have hphase (x y : ZMod N) :
      weighted (expandTag e t) (expandPhase e) (fun a => W a.1) x y =
        ∑ a : J, ∑ u : UnitIndex N,W a*cos2 (t a ((u:ZMod N)*x)-t a ((u:ZMod N)*y)) := by
    unfold weighted
    simp_rw [dot_expand,Fintype.sum_prod_type]
  calc
    _ = (∑ a : J, ∑ u : UnitIndex N,W a*atomRow (fun x => t a ((u:ZMod N)*x)) h) +
        (D * (Fintype.card (UnitIndex N):ℤ))*zeroCount h := by
      unfold row zeroCount
      simp_rw [hphase]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      unfold atomRow
      rw [mul_sum]
    _ = _ := by
      unfold orbitSum baseRow
      simp_rw [atomRow_unit,zeroCount_unit,sum_add_distrib]
      rw [sum_comm]
      simp
      ring

/-- All proper gcd class rows vanish: the orbit-averaged seed
certificate then supplies a physical finite positive-time law. -/
theorem finiteUniform_orbit_certificate (hn : 3≤N)
    (t : J → ZMod N → ZMod 6) (W : J → ℤ) (D : ℤ)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a (p : ℕ), p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hz : ∀ a j,CyclePilotFourier.eigenvalue j=0 → t a j=0)
    (hD : 0<D) (hW : ∀ a,0≤W a) (hWs : ∑ a,W a=99*D)
    (hclass : ∀ g ∈ N.divisors, g≠N → classSum (baseRow t W D) g=0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ s ∈ T,0<s) ∧
      (∀ s ∈ T,0≤w s) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod N,
        (T.map (fun s => w s * Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj s i j))).sum=1/N := by
  classical
  let e := Fintype.equivFin (J × UnitIndex N)
  apply finiteUniform_integer_certificate hn (expandTag e t) (expandPhase e)
    (fun a => W a.1) (D*(Fintype.card (UnitIndex N):ℤ))
  · intro j
    funext i
    simp [expandTag,hs]
  · intro p hp hd j
    funext i
    simp only [Finset.sum_apply,expandTag]
    exact unit_fibre_zero (t (e.symm i).1) (hf (e.symm i).1) (e.symm i).2 p hp hd j
  · intro j hj
    funext i
    exact hz _ _ (zero_eigen_unit (e.symm i).2 j hj)
  · apply mul_pos hD
    exact_mod_cast Fintype.card_pos
  · intro a
    exact hW a.1
  · rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ]
    simp_rw [nsmul_eq_mul]
    rw [← mul_sum,hWs]
    ring
  · intro h hh
    rw [expanded_row_eq_orbitSum]
    apply orbitSum_zero_of_classSum_zero
    have hdiv : h.val.gcd N ∈ N.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne N⟩
    apply hclass _ hdiv
    intro he
    have hdv := Nat.gcd_dvd_left h.val N
    rw [he] at hdv
    exact hh ((ZMod.val_eq_zero h).mp (Nat.eq_zero_of_dvd_of_lt hdv (ZMod.val_lt h)))

/-- Checking only the divisor kernel aggregates suffices for the
physical orbit certificate. The constant is the zero-displacement row. -/
theorem finiteUniform_orbit_aggregates (hn : 3≤N)
    (t : J → ZMod N → ZMod 6) (W : J → ℤ) (D : ℤ)
    (hs : ∀ a j,t a (-j)=t a j)
    (hf : ∀ a (p : ℕ), p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hz : ∀ a j,CyclePilotFourier.eigenvalue j=0 → t a j=0)
    (hD : 0<D) (hW : ∀ a,0≤W a) (hWs : ∑ a,W a=99*D)
    (C : ℤ)
    (hagg : ∀ v∈N.divisors,
      (∑ h : ZMod N, if v∣h.val.gcd N then baseRow t W D h else 0)=C) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ s ∈ T,0<s) ∧
      (∀ s ∈ T,0≤w s) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod N,
        (T.map (fun s => w s * Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj s i j))).sum=1/N := by
  apply finiteUniform_orbit_certificate hn t W D hs hf hz hD hW hWs
  intro g hg hne
  rw [class_sums_of_constant_aggregates _ C hagg g hg,ite_eq_right hne]

#print axioms dot_expand
#print axioms expanded_row_eq_orbitSum
#print axioms finiteUniform_orbit_certificate
#print axioms finiteUniform_orbit_aggregates
end CyclePilotSixthCertificate
