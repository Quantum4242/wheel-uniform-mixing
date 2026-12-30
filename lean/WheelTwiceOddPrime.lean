import WheelTwiceOddTransfer
import WheelTwiceOddPrimeLabel
import CyclePilotDoubleOddSpectrum

noncomputable section
namespace WheelTwiceOddPrime
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies WheelOddReference WheelLabelLaw WheelCycleLift
open CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotDoubleOddSpectrum CyclePilotPrimePowerSigned
set_option maxHeartbeats 1500000

theorem nonsquare {p:ℕ} (ho:Odd p) : ¬IsSquare (2*p+1) := by
  rintro ⟨a,ha⟩
  have hh:(2*p+1)%4=3 := by obtain ⟨r,hr⟩:=ho; omega
  have hh':a*a%4=3 := by simpa [ha] using hh
  rw [Nat.mul_mod] at hh'
  have := Nat.mod_lt a (by decide:0<4)
  interval_cases (a%4) <;> norm_num at hh'

/-- Signed spectral word transfer for a prime rim core. -/
theorem signed_sound {h:ℕ} [NeZero (2*h+1)] [NeZero (2*(2*h+1))]
    {F:Type} [AddCommGroup F] (hp:Nat.Prime (2*h+1))
    (f:ZMod (2*h+1)→F) (hf:sound lam f) :
    sound (lam (N:=2*(2*h+1))) (fun x=>paritySign x • (f (oddPart x), (1:ZMod (2*h+1)))) := by
  classical
  intro w hw
  let p:=2*h+1
  have ho:Odd p := ⟨h,rfl⟩
  let a : ZMod (2*p)→ℤ := fun x=>w x*paritySign x
  have hz : ∑ x:ZMod (2*p),a x • lam (oddPart x:ZMod p)=0 := by
    simp_rw [a,mul_zsmul,← lam_signed ho]
    simpa [freq,zsmul_eq_mul] using hw
  let u : ZMod p→ℤ := fun y=>∑ x:ZMod (2*p),if oddPart x=y then a x else 0
  have push {G:Type} [AddCommGroup G] (v:ZMod p→G) :
      ∑ y,u y • v y=∑ x:ZMod (2*p),a x • v (oddPart x) := by
    simp only [u,sum_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [ite_smul,zero_smul]
    rw [sum_eq_single (oddPart x)]
    · simp
    · intro y _ hn; simp [Ne.symm hn]
    · simp
  have hu : freq lam u=0 := by
    simpa [freq,zsmul_eq_mul] using (push (G:=ℝ) lam).trans hz
  have hF := hf u hu
  have hfirst : ∑ x:ZMod (2*p),a x • f (oddPart x)=0 := (push f).symm.trans hF
  have hc : sound (lam (N:=p)) (fun _=> (1:ZMod p)) := by
    intro v hv
    apply CyclePilotProjection.real_relation_all_orders hp.one_lt v (fun _=> (1:ZMod p)) _ (by simp)
    · intro r hr hd j
      rcases (Nat.dvd_prime hp).mp hd with e|e
      · exact False.elim (hr.ne_one e)
      subst r
      simp [ZMod.card,Fintype.card_fin]
    · intro j hj
      exact False.elim (CyclePilotAxis.odd_eigenvalue_ne_zero ho j hj)
    · simp only [freq] at hv
      simp only [eigenvalue_real]
      exact_mod_cast hv
  have hcharge : ∑ x:ZMod (2*p),(a x:ZMod p)=0 := by
    have he := (push (fun _ :ZMod p => (1:ZMod p))).symm.trans (hc u hu)
    simpa [zsmul_eq_mul] using he
  rw [Prod.ext_iff]
  constructor
  · simpa [tag,Prod.fst_sum,Prod.smul_fst,mul_zsmul,a] using hfirst
  · simpa [tag,Prod.snd_sum,Prod.smul_snd,mul_zsmul,zsmul_eq_mul,a] using hcharge

/-- All twice-prime rims, p≥5, using the full p−2 label separator. -/
theorem late {h:ℕ} (hp:Nat.Prime (2*h+1)) (hp5:5≤2*h+1)
    (B:ℝ) (hB:0≤B) : ∀ [NeZero (2*(2*h+1))],lateLaw (2*(2*h+1)) B := by
  classical
  intro inst
  let p:=2*h+1
  letI : NeZero p := ⟨by omega⟩
  obtain ⟨ip,f,hf,hsep⟩ := WheelTwiceOddPrimeLabel.complete_label hp hp5
  letI : NeZero (p-2) := ip
  let F:=ZMod (p-2)×ZMod p
  let f2 : ZMod (2*p)→F := fun j=>paritySign j • (f (oddPart j), (1:ZMod p))
  have ho:Odd p := ⟨h,rfl⟩
  have hoF:Odd (Fintype.card F) := by
    simp only [F,Fintype.card_prod,ZMod.card]
    exact (show Odd (p-2) from ⟨h-1,by omega⟩).mul ho
  obtain ⟨a,ha⟩ := odd_card_half hoF (f2 0)
  have hq:=WheelClockArithmetic.clock_sound (n:=2*p) (nonsquare ho)
  let g := liftTag f2 a
  have hg:sound frequencies g := lift_sound f2 a ha (odd_card_double hoF) (signed_sound hp f hf) hq
  have hg0:g (.inl ())=0 := rfl
  have hr (i:ZMod (2*p)) (hi:i≠0) : g (r i)=f2 i := by simp [g,liftTag,r,hi]
  have hsign (i j:ZMod (2*p)) (hij:i.val%2=j.val%2) : paritySign i=paritySign j := by simp [paritySign,hij]
  have hne : (1:ZMod p)≠ -1 := by
    intro he
    have he' : (2:ZMod p)=0 := by linear_combination he
    have hv : ((2:ℕ):ZMod p).val=0 := congrArg ZMod.val he'
    rw [ZMod.val_natCast_of_lt (by omega:p>2)] at hv
    omega
  apply WheelTwiceOddTransfer.from_signed_labels (m:=p) (F:=ZMod (p-2)) (C:=ZMod p)
    (by omega) (by rw [ZMod.card]; omega) (by rw [ZMod.card]; omega) hq g hg hg0 _ _ B hB
  · intro i j hi hj hn hij he
    rw [hr i hi,hr j hj] at he
    change paritySign i • f (oddPart i)=paritySign j • f (oddPart j) at he
    rw [← hsign i j hij] at he
    have he' : f (oddPart i)=f (oddPart j) := by
      unfold paritySign at he
      split_ifs at he <;> simpa using he
    apply hn
    rw [lam_signed ho,lam_signed ho,hsign i j hij,hsep _ _ he']
  · intro i j hi hj
    rw [hr i hi,hr j hj]
    change paritySign i • (1:ZMod p)=paritySign j • (1:ZMod p) ↔ _
    by_cases hi':i.val%2=0 <;> by_cases hj':j.val%2=0
    <;> simp [paritySign,hi',hj',hne,Ne.symm hne]
    <;> omega

#print axioms late
end WheelTwiceOddPrime
