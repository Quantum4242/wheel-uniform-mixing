import CyclePilotAxisLift

open scoped BigOperators
namespace CyclePilotAxis
open Finset

/-- Multiplying the top prime digit by a unit only permutes the full
prime fibre in a larger modulus q*p. -/
theorem scaled_top_fibre_sum {A : Type*} [AddCommGroup A]
    (p q c : ℕ) [NeZero p] [NeZero (q*p)] (hp : Nat.Prime p) (hc : ¬ p∣c)
    (g : ZMod (q*p) → A) (j : ZMod (q*p)) :
    ∑ l : Fin p, g (j+(l:ℕ) • ((q*c:ℕ):ZMod (q*p))) =
      ∑ l : Fin p, g (j+(l:ℕ) • (q:ZMod (q*p))) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hunit : (c:ZMod p)≠0 := fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let e : Fin p ≃ Fin p := (finResidue p).trans
    ((Equiv.mulRight₀ (c:ZMod p) hunit).trans (finResidue p).symm)
  have he (l : Fin p) : (e l : ℕ) ≡ (l:ℕ)*c [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← finResidue_apply p (e l)]
    change (finResidue p) ((finResidue p).symm (finResidue p l * c)) = _
    rw [Equiv.apply_symm_apply, finResidue_apply, Nat.cast_mul]
  have he' (l : Fin p) : (e l : ℕ) • (q:ZMod (q*p)) =
      (l:ℕ) • ((q*c:ℕ):ZMod (q*p)) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((he l).mul_left' q)
    push_cast at h
    simp only [nsmul_eq_mul, Nat.cast_mul]
    linear_combination h
  calc
    _ = ∑ l : Fin p, g (j+(e l:ℕ) • (q:ZMod (q*p))) := by
      apply sum_congr rfl
      intro l hl
      rw [he']
    _ = _ := e.sum_comp (fun l : Fin p => g (j+(l:ℕ) • (q:ZMod (q*p))))

variable {I : Type*} [DecidableEq I] {N : ℕ} [NeZero N]
variable {p q : I → ℕ} [∀ i, NeZero (p i)] [∀ i, NeZero (q i*p i)]

/-- Mixed prime-power axis lift. The axis q_i*p_i is allowed to have
an arbitrary lower digit modulus q_i. Other axes must divide N/p_i,
and p_i must not divide the cofactor N/(q_i*p_i) (unit top-digit step).
These hypotheses are elementary for the exact prime-power factors. -/
theorem power_axis_label_fibre_zero {A : Type*} [AddCommGroup A]
    (d : ∀ i, q i*p i∣N) (hp : ∀ i, Nat.Prime (p i))
    (hother : ∀ i k, k≠i → q k*p k∣N/p i)
    (hunit : ∀ i, ¬ p i∣N/(q i*p i))
    (g : (∀ i, ZMod (q i*p i)) → A)
    (hg : ∀ x i, ∑ l : Fin (p i), g
      (Function.update x i (x i+(l:ℕ) • (q i:ZMod (q i*p i))))=0)
    (i : I) (j : ZMod N) :
    ∑ l : Fin (p i), g (axisPoint d (j+(l:ℕ) • ((N/p i:ℕ):ZMod N)))=0 := by
  have hs (l : ℕ) : axisPoint d (j+l • ((N/p i:ℕ):ZMod N)) =
      Function.update (axisPoint d j) i
        (axisPoint d j i+l • ((N/p i:ℕ):ZMod (q i*p i))) := by
    funext k
    by_cases hk : k=i
    · subst k
      simp only [axisPoint,map_add,map_nsmul,map_natCast,Function.update_self]
    · have hz : ((N/p i:ℕ):ZMod (q k*p k))=0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hother i k hk)
      simp only [axisPoint,map_add,map_nsmul,map_natCast,hz,nsmul_zero,add_zero,Function.update_of_ne hk]
  have hd : p i∣N := dvd_trans (dvd_mul_left _ _) (d i)
  have he : N/p i = q i*(N/(q i*p i)) := by
    apply Nat.eq_of_mul_eq_mul_right (hp i).pos
    rw [Nat.div_mul_cancel hd]
    calc
      N = (N/(q i*p i))*(q i*p i) := (Nat.div_mul_cancel (d i)).symm
      _ = _ := by ring
  simp_rw [hs, he]
  rw [scaled_top_fibre_sum (p i) (q i) (N/(q i*p i)) (hp i) (hunit i)
    (fun y => g (Function.update (axisPoint d j) i y)) (axisPoint d j i)]
  exact hg _ _

#print axioms scaled_top_fibre_sum
#print axioms power_axis_label_fibre_zero
end CyclePilotAxis

