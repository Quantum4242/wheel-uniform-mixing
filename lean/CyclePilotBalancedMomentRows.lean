import CyclePilotBalancedMoment

noncomputable section
namespace CyclePilotBalancedMomentRows
open Finset CyclePilotBalancedMoment CyclePilotBalancedRows
open scoped ComplexConjugate
variable {q n : ℕ} [Fact q.Prime]
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem diff_row_raw (f : G→ZMod q→ZMod q) (C : G→V q n)
    (hC : ∀ i j,C i=C j ↔ i=j ∨ i= -j) (a : G) (c : ZMod q) :
    (∑ i : G,∑ b : ZMod q,∑ j : U q×V q n,
      (atom f C j (i+a) (b+c):ℂ)*conj (atom f C j i b:ℂ)) =
      (Fintype.card (V q n):ℂ)*(∑ i : G,∑ b:ZMod q,rowKernel f a c i b : ℤ) := by
  classical
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_diff]
  simp only [hC,rowKernel]
  split_ifs <;> simp [ZMod.card] <;> ring

theorem sum_row_raw (f : G→ZMod q→ZMod q) (C : G→V q n)
    (hC : ∀ i j,C i+C j≠0) (a : G) (c : ZMod q) :
    (∑ i : G,∑ b : ZMod q,∑ j : U q×V q n,
      (atom f C j (i+a) (b+c):ℂ)*(atom f C j i b:ℂ)) = 0 := by
  simp_rw [sum_sum f C hC]
  simp

theorem diff_nonzero_raw (f : G→ZMod q→ZMod q) (C : G→V q n)
    (hC : ∀ i j,C i=C j ↔ i=j ∨ i= -j)
    (hG : Function.Bijective (fun i:G=>i+i))
    (hH : Function.Bijective (fun b:ZMod q=>b+b))
    (hf : ∀ i b,f (-i) (-b)=f i b)
    (hinj : ∀ i,i≠0 → Function.Injective (f i))
    (a : G) (ha : a≠0) (c : ZMod q) :
    (∑ i : G,∑ b : ZMod q,∑ j : U q×V q n,
      (atom f C j (i+a) (b+c):ℂ)*conj (atom f C j i b:ℂ)) = 0 := by
  rw [diff_row_raw f C hC,nonzero_shift f hG hH hf hinj a ha c]
  simp

theorem diff_axis_raw (f : G→ZMod q→ZMod q) (C : G→V q n)
    (hC : ∀ i j,C i=C j ↔ i=j ∨ i= -j)
    (hH : Function.Bijective (fun b:ZMod q=>b+b))
    (hinj : ∀ i,i≠0 → Function.Injective (f i))
    (hzero : ∀ b b',f 0 b=f 0 b' ↔ b=b' ∨ b= -b')
    (c : ZMod q) (hc : c≠0) :
    (∑ i : G,∑ b : ZMod q,∑ j : U q×V q n,
      (atom f C j i (b+c):ℂ)*conj (atom f C j i b:ℂ)) =
      -(Fintype.card (V q n):ℂ)*((Fintype.card G:ℂ)-1)*(q:ℂ) := by
  have h := diff_row_raw f C hC 0 c
  rw [pure_axis f hH hinj hzero c hc] at h
  push_cast at h
  simp only [add_zero,ZMod.card] at h
  rw [h]
  ring

theorem double_zmod {m : ℕ} [NeZero m] (hm : Odd m) :
    Function.Bijective (fun i : ZMod m=>i+i) := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 2 m).2 hm.coprime_two_left
  have hu' : (u:ZMod m)=2 := by exact_mod_cast hu
  have hi : Function.Injective (fun i : ZMod m=>i+i) := by
    intro i j h
    change i+i=j+j at h
    rw [←two_mul,←two_mul,← hu'] at h
    have h' := congrArg (fun a:ZMod m=>(↑u⁻¹:ZMod m)*a) h
    simpa [←mul_assoc] using h'
  exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩

#print axioms diff_row_raw
#print axioms sum_row_raw
#print axioms diff_nonzero_raw
#print axioms diff_axis_raw
#print axioms double_zmod
end CyclePilotBalancedMomentRows
