import WheelOddFamilies
import CyclePilotPrimePowerPhysical

noncomputable section
namespace WheelPrime
open scoped BigOperators
open Finset WheelOddFamilies CyclePilotPrimePowerPhysical CyclePilotAxis
variable {n:ℕ} [NeZero n]

private theorem rep_neg (i:ZMod n) : representative (-i)=representative i := by
  by_cases h:i=0
  · simp [h,representative]
  · have hv : i.val≠0 := fun h'=>h ((ZMod.val_eq_zero i).mp h')
    have hv' := ZMod.val_lt i
    rw [representative,representative,val_neg_reflect]
    simp only [CyclePilotReduction.reflectExponent,if_neg hv]
    rw [show n-(n-i.val)=i.val by omega,min_comm]

/-- At odd prime rim orders at least eleven a prime's single full
fiber is the only label constraint. Distinct reflection representatives
fit in the odd group of order n-4; correct the label at zero to make the
whole fiber sum zero. -/
theorem prime_lateLaw (hp:n.Prime) (hn:11≤n) (hns:¬IsSquare (n+1))
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  have ho : Odd n := hp.odd_of_ne_two (by omega)
  letI : NeZero (n-4) := ⟨by omega⟩
  let g : ZMod n→ZMod (n-4) := fun j=>(representative j:ℕ)
  let f : ZMod n→ZMod (n-4) := fun j=>if j=0 then -(∑ i,g i) else g j
  have hg0 : g 0=0 := by simp [g,representative]
  have hf0 : ∑ j,f j=0 := by
    have he (j:ZMod n) : f j = g j + if j=0 then -(∑ i,g i) else 0 := by
      by_cases h:j=0 <;> simp [f,h,hg0]
    simp_rw [he]
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
    exact add_neg_cancel _
  have hs (j:ZMod n) : f (-j)=f j := by
    by_cases hj:j=0
    · simp [hj]
    · simp [f,hj,g,rep_neg]
  have hf (p:ℕ) (hpp:p.Prime) (hd:p∣n) (j:ZMod n) :
      ∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0 := by
    rcases (Nat.dvd_prime hp).mp hd with h|h
    · exact False.elim (hpp.ne_one h)
    subst p
    rw [Nat.div_self hp.pos]
    simp only [Nat.cast_one,nsmul_eq_mul,mul_one]
    have h := (finResidue n).sum_comp (fun a:ZMod n=>f (j+a))
    simp only [finResidue_apply] at h
    rw [h]; change (∑ i, f ((Equiv.addLeft j) i))=0; rw [Equiv.sum_comp (Equiv.addLeft j) f,hf0]
  apply from_harmonic ho (by omega) hns B hB f hs hf
  · intro i j hi hj hij hij' he
    have he' : g i=g j := by simpa [f,hi,hj] using he
    have hr (a:ZMod n) : representative a<n-4 := by
      have := representative_half ho a
      omega
    have hrep := congrArg ZMod.val he'
    change (representative i:ZMod (n-4)).val=(representative j:ZMod (n-4)).val at hrep
    rw [ZMod.val_natCast_of_lt (hr i),ZMod.val_natCast_of_lt (hr j)] at hrep
    exact (representative_eq_reflect_pair i j hrep).elim hij hij'
  · rw [ZMod.card]; obtain ⟨k,hk⟩ := ho; exact ⟨k-2,by omega⟩
  · rw [ZMod.card]; omega
  · rw [ZMod.card]; omega

#print axioms prime_lateLaw
end WheelPrime

