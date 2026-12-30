import CyclePilotPairPhaseReadout
import CyclePilotRealIff

/-! Physical zero-gap and cross-parity source/target counts for every
four-divisible cycle. -/
noncomputable section
namespace CyclePilotCorrelatedParity
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotEvenGapCount CyclePilotProjection CyclePilotPairPhaseReadout

variable {m : ℕ} [NeZero (2*m)]

theorem zero_indices (hm : Even m) (x : ZMod (2*m)) :
    lam x=0 ↔ x.val=m/2 ∨ x.val=2*m-m/2 := by
  have hpos : 0<m := by have := NeZero.pos (2*m); omega
  let d : ZMod (2*m) := (m:ℕ)
  have hdval : d.val=m := ZMod.val_natCast_of_lt (by omega)
  have hd : d≠0 := by intro he; simp [he] at hdval; omega
  have heven : d.val%2=0 := by
    rw [hdval]
    obtain ⟨r,hr⟩ := hm
    omega
  have hdiv : 2 ∣ 2*m := ⟨m,rfl⟩
  have hf := eigenvalue_fibre_sum 2 Nat.prime_two hdiv x
  rw [show (2*m:ℕ)/2=m by omega] at hf
  have hf' : CyclePilotFourier.eigenvalue x + CyclePilotFourier.eigenvalue (x+d)=0 := by
    simpa [d,Fin.sum_univ_two] using hf
  have hl : lam x+lam (x+d)=0 := by
    simpa [lam,Complex.add_re] using congrArg Complex.re hf'
  have hEq : lam x=0 ↔ lam (x+d)=lam x := by
    constructor <;> intro h <;> linarith
  rw [hEq,equal_gaps_even_shift d hd heven x,hdval]
  obtain ⟨r,hr⟩ := hm
  omega

theorem zero_count (hm : Even m) (v : ℝ) :
    ∑ x : ZMod (2*m), (if lam x=0 then v else 0) = 2*v := by
  classical
  have hpos : 0<m := by have := NeZero.pos (2*m); omega
  obtain ⟨r,hr⟩ := hm
  let a : ZMod (2*m) := (m/2:ℕ)
  let b : ZMod (2*m) := (2*m-m/2:ℕ)
  have ha : a.val=m/2 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val=2*m-m/2 := ZMod.val_natCast_of_lt (by omega)
  have hab : a≠b := by intro h; rw [h,hb] at ha; omega
  have ht (x : ZMod (2*m)) : (if lam x=0 then v else 0) =
      (if x=a then v else 0)+(if x=b then v else 0) := by
    have he : lam x=0 ↔ x=a ∨ x=b := by
      rw [zero_indices ⟨r,hr⟩ x]
      have hA : x.val=m/2 ↔ x=a := by
        rw [← ha]
        exact ⟨fun h => ZMod.val_injective _ h,fun h => congrArg ZMod.val h⟩
      have hB : x.val=2*m-m/2 ↔ x=b := by
        rw [← hb]
        exact ⟨fun h => ZMod.val_injective _ h,fun h => congrArg ZMod.val h⟩
      exact or_congr hA hB
    simp only [he]
    by_cases hxa : x=a
    · simp [he,hxa,hab]
    · by_cases hxb : x=b <;> simp [he,hxa,hxb,Ne.symm hab]
  simp_rw [ht,sum_add_distrib]
  simp
  ring

def pairTarget (c d : ℝ) (x y : ZMod (2*m)) : ℝ :=
    if x.val%2=y.val%2 then c else if lam x=0 ∨ lam y=0 then c else d

theorem pairTarget_symm (c d : ℝ) (x y : ZMod (2*m)) :
    pairTarget c d x y=pairTarget c d y x := by
  by_cases h : x.val%2=y.val%2
  · simp only [pairTarget,if_pos h,if_pos h.symm]
  · by_cases hz : lam x=0 ∨ lam y=0
    · simp only [pairTarget,if_neg h,if_neg (Ne.symm h),if_pos hz,if_pos (or_comm.mp hz)]
    · have hz' : ¬(lam y=0 ∨ lam x=0) := fun h => hz (or_comm.mp h)
      simp only [pairTarget,if_neg h,if_neg (Ne.symm h),if_neg hz,if_neg hz']

theorem correlated_target_sum (hm : Even m) (d : ZMod (2*m)) (hd : d≠0) (c z : ℝ) :
    (∑ x : ZMod (2*m), if lam (x+d)=lam x then 1 else pairTarget c z (x+d) x) =
      if d.val%2=0 then 2+((2*m:ℕ)-2:ℝ)*c else 4*c+((2*m:ℕ)-4:ℝ)*z := by
  classical
  by_cases he : d.val%2=0
  · rw [if_pos he]
    have ht (x : ZMod (2*m)) : pairTarget c z (x+d) x=c := by
      unfold pairTarget
      rw [if_pos ((parity_preserved_iff x d).2 he)]
    simp_rw [ht]
    have hh := parity_target_sum d hd 1 c
    simp only [(parity_preserved_iff _ d).2 he,if_true,if_pos he,mul_one] at hh
    simpa using hh
  · rw [if_neg he]
    have ht (x : ZMod (2*m)) :
        (if lam (x+d)=lam x then 1 else pairTarget c z (x+d) x) =
        z+(if lam x=0 then c-z else 0)+(if lam (x+d)=0 then c-z else 0) := by
      have hn := equal_gaps_odd_shift d he x
      have hpar : (x+d).val%2≠x.val%2 := fun h => he ((parity_preserved_iff x d).1 h)
      rw [if_neg hn]
      unfold pairTarget
      rw [if_neg hpar]
      by_cases hx : lam x=0
      · have hy : lam (x+d)≠0 := fun h => hn (h.trans hx.symm)
        simp [hx,hy] <;> ring
      · by_cases hy : lam (x+d)=0 <;> simp [hx,hy] <;> ring
    simp_rw [ht,sum_add_distrib]
    rw [zero_count hm]
    have hshift : ∑ x : ZMod (2*m), (if lam (x+d)=0 then c-z else 0) =
        ∑ x : ZMod (2*m), (if lam x=0 then c-z else 0) :=
      Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
    rw [hshift,zero_count hm]
    simp [ZMod.card]
    ring

#print axioms zero_indices
#print axioms zero_count
#print axioms correlated_target_sum
end CyclePilotCorrelatedParity
