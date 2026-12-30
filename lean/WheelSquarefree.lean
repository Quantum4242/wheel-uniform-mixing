import WheelCycleLift
import CyclePilotCoordinateTuple

noncomputable section
namespace WheelSquarefree
open Finset CyclePilotPrimeList CyclePilotTuple CyclePilotAxis CyclePilotCharacterWindow CyclePilotFullRootLabel
open WheelPhaseLaw WheelLabelLaw WheelCycleLift
variable {n : ℕ} [NeZero n]
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

private theorem prod_odd (lo : List PrimeNat) (hlo:∀ p∈lo,5≤p.val) :
    Odd ((lo.map Subtype.val).prod) := by
  induction lo with
  | nil => simp
  | cons a lo ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (a.property.odd_of_ne_two (by have := hlo a (by simp); omega)).mul
      (ih (fun p hp=>hlo p (List.mem_cons_of_mem _ hp)))

/-- Inherited strict-top labels for every composite squarefree odd
rim whose least prime factor is at least five. The stronger wheel
budget follows from the nonempty lower-axis product, not enumeration.
Only the separate clock-independence arithmetic input remains. -/
theorem squarefree_composite_from_clock (hn:9≤n) (ho:Odd n) (hsq:Squarefree n)
    (hcomp:¬Nat.Prime n)
    (hmin:∀ p:ℕ,Nat.Prime p→p∣n→5≤p)
    (B:ℝ) (hB:0≤B) (hq:sound frequencies (qtag (n:=n))) :
    ∃ (K : Type) (_ : Fintype K) (t w:K→ℝ), Fintype.card K≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ) := by
  classical
  obtain ⟨lo,r,he,hord,hlt⟩ := ordered_split n (by omega)
  have hp (p:PrimeNat) (h:p∈orderedPrimes n) := hmin p p.property ((prime_mem n p).mp h)
  have hlo : ∀ p∈lo,5≤p.val := fun p h=>hp p (he ▸ List.mem_append_left [r] h)
  have hr : 5≤r.val := hp r (he ▸ List.mem_append_right lo (by simp))
  have hN := ordered_product n hsq
  rw [he,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hN
  have hlo_ne : lo≠[] := by
    intro h
    simp [h] at hN
    exact hcomp (hN ▸ r.property)
  have hprod : 5≤(lo.map Subtype.val).prod := by
    cases lo with
    | nil => contradiction
    | cons a l =>
      simp only [List.map_cons,List.prod_cons]
      have hh := tuple_length_positive l
      have ha := hlo a (by simp)
      nlinarith
  obtain ⟨m,hmr,hmcard,hmlo⟩ := choose_top_all r hr lo hlt
  have hm5 : 5≤m.val := by
    cases lo with
    | nil => contradiction
    | cons a l => exact (hlo a (by simp)).trans (hmlo a (by simp))
  have hchar : ringChar (ZMod r.val)≠2 := by
    rw [ringChar.eq (ZMod r.val) r.val]; omega
  have hunit : (r.val:ZMod m.val)≠0 := by
    intro he'
    have hd := (ZMod.natCast_eq_zero_iff r.val m.val).1 he'
    rcases (Nat.dvd_prime r.property).1 hd with hh|hh
    · exact m.property.ne_one hh
    · omega
  obtain ⟨g,hgs,hg⟩ := CyclePilotReflectionAxis.exists_top (Q:=ZMod r.val) (F:=ZMod m.val) hchar
    (by simpa using hmcard) (by simpa using hunit)
  obtain ⟨G,hG,hi⟩ := label_from_top r m lo hlo hr hord hmlo hlt g hgs hg
  let F := Tuple (lo++[m])
  have hcard : Fintype.card F=(lo.map Subtype.val).prod*m.val := by
    simp [F,card_tuple,List.map_append,List.prod_append]
  have hFodd : Odd (Fintype.card F) := by
    rw [hcard]
    exact (prod_odd lo hlo).mul (m.property.odd_of_ne_two (by omega))
  have hFm : 1<Fintype.card F := by rw [hcard]; nlinarith
  have hFmn : Fintype.card F<n-2 := by
    rw [hcard]
    have hh := Nat.mul_le_mul_left ((lo.map Subtype.val).prod) (Nat.succ_le_of_lt hmr)
    rw [Nat.mul_succ,hN] at hh
    omega
  have hpack : ∃ G' : Tuple (orderedPrimes n)→F,
      Harmonic (orderedPrimes n) G' ∧
      ∀ x y,G' x=G' y ↔ x=y ∨ x=neg (orderedPrimes n) y := by
    rw [he]
    exact ⟨G,hG,hi⟩
  obtain ⟨G',hG',hi'⟩ := hpack
  let f : Coordinates n→F := fun x=>G' (packCoordinates x)
  have hinj (x y : Coordinates n) : f x=f y ↔ y=x ∨ y=(fun i=> -x i) :=
    reflect_coordinates G' hi' x y
  exact odd_squarefree_from_axes ho hn hsq B hB f
    (fun x=>(hinj _ _).mpr (Or.inr (by funext i; simp)))
    (harmonic_coordinates G' hG') (fun x y h=>(hinj x y).mp h) hFodd hFm hFmn hq

#print axioms squarefree_composite_from_clock
end WheelSquarefree

