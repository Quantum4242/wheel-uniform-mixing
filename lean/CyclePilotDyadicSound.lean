import CyclePilotDyadicLabels
import CyclePilotRealIff

/-! Actual spectral relation preservation follows from the certified local
reflection, prime-fibre, and zero-eigenvalue characterization. -/
noncomputable section
namespace CyclePilotDyadicLabels
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotEvenGapCount CyclePilotProjection CyclePilotCharacterWindow CyclePilotPrimePowerPhysical

variable {b : ℕ} [NeZero (8*b)]

theorem dyadic_zero_label (x : ZMod (8*b)) (hx : CyclePilotFourier.eigenvalue x=0) :
    label x=0 := by
  have hN : 0<8*b := NeZero.pos _
  have hhalf : (4*b:ℕ)<8*b := by omega
  let d : ZMod (8*b) := (4*b:ℕ)
  have hdval : d.val=4*b := ZMod.val_natCast_of_lt hhalf
  have hd : d≠0 := by intro he; simp [he] at hdval; omega
  have hdp : d.val%2=0 := by rw [hdval]; omega
  have hdiv : 2 ∣ 8*b := ⟨4*b, by ring⟩
  have hf := CyclePilotProjection.eigenvalue_fibre_sum 2 Nat.prime_two hdiv x
  have hh : (8*b:ℕ)/2=4*b := by omega
  rw [hh] at hf
  simp [Fin.sum_univ_two,hx,d] at hf
  have hl : lam (x+d)=lam x := by
    unfold lam
    rw [hx]
    simpa [d,Nat.cast_mul] using congrArg Complex.re hf
  have he : x+d = -x := by
    rcases (lam_eq_iff _ _).1 hl with he|he
    · exact False.elim (hd (by linear_combination he))
    · exact he
  have hv := congrArg ZMod.val he
  rw [ZMod.val_add,hdval,val_neg_reflect] at hv
  unfold CyclePilotReduction.reflectExponent at hv
  have hhx := ZMod.val_lt x
  have hz : x.val=2*b ∨ x.val=6*b := by
    by_cases hzero : x.val=0
    · rw [hzero,zero_add,if_pos rfl,Nat.mod_eq_of_lt hhalf] at hv
      omega
    · rw [if_neg hzero] at hv
      by_cases hlt : x.val<4*b
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : 8*b≤x.val+4*b),Nat.mod_eq_of_lt (by omega)] at hv
        omega
  have hr : ref b x.val=2*b := by
    rcases hz with hz|hz
    · unfold ref
      rw [hz,min_eq_left (by omega)]
    · unfold ref
      rw [hz,min_eq_right (by omega)]
      omega
  have hmod : x.val%2=0 := by omega
  apply Prod.ext
  · simp [label,signedOrdinal,hr]
  · simp [label,hmod]

theorem dyadic_sound (hp : ∀ p : ℕ, Nat.Prime p → p ∣ 8*b → p=2) :
    sound (fun x : ZMod (8*b) => lam x) label := by
  intro w hw
  have hN : 1<8*b := by have := NeZero.pos (8*b); omega
  have hf : ∀ p : ℕ, Nat.Prime p → p∣8*b → ∀ j : ZMod (8*b),
      ∑ l : Fin p, label (j+(l:ℕ) • ((8*b/p:ℕ):ZMod (8*b)))=0 := by
    intro p hprime hd j
    have he := hp p hprime hd
    subst p
    rw [show (8*b:ℕ)/2=4*b by omega]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_nsmul, add_zero, one_nsmul]
    rw [label_half_shift,add_neg_cancel]
  have hc : ∑ j, (w j:ℂ)*CyclePilotFourier.eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    unfold freq at hw
    exact_mod_cast hw
  exact (real_relation_all_orders_iff hN label).2
    ⟨label_reflect,hf,dyadic_zero_label⟩ w hc

#print axioms dyadic_zero_label
#print axioms dyadic_sound
end CyclePilotDyadicLabels
