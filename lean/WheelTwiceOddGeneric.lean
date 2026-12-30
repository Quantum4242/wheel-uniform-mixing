import WheelTwiceOddPrime
import WheelTwiceOddPrimeLabel
import CyclePilotDoubleOddSpectrum

noncomputable section
namespace WheelTwiceOddGeneric
open scoped BigOperators
open Finset WheelPhaseLaw WheelOddFamilies WheelOddReference WheelLabelLaw WheelCycleLift
open CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotDoubleOddSpectrum CyclePilotPrimePowerSigned
set_option maxHeartbeats 1500000

/-- Signed lift of any legal reflection-separating label together with
a legal constant charge on the odd core. -/
theorem signed_sound {p:ℕ} [NeZero p] [NeZero (2*p)]
    {F C:Type} [AddCommGroup F] [AddCommGroup C] (ho:Odd p)
    (f:ZMod p→F) (hf:sound lam f) (e:C) (hc:sound (lam (N:=p)) (fun _=>e)) :
    sound (lam (N:=2*p)) (fun x=>paritySign x • (f (oddPart x),e)) := by
  classical
  intro w hw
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
  have hcharge : ∑ x:ZMod (2*p),a x • e=0 := (push (fun _=>e)).symm.trans (hc u hu)
  rw [Prod.ext_iff]
  constructor
  · simpa [tag,Prod.fst_sum,Prod.smul_fst,mul_zsmul,a] using hfirst
  · simpa [tag,Prod.snd_sum,Prod.smul_snd,mul_zsmul,a] using hcharge

theorem late_from_label {p:ℕ} [NeZero p] [NeZero (2*p)]
    {F C:Type} [Fintype F] [DecidableEq F] [AddCommGroup F] [Fintype C] [DecidableEq C] [AddCommGroup C]
    (hp:3≤p) (ho:Odd p) (hFo:Odd (Fintype.card F)) (hCo:Odd (Fintype.card C))
    (hF:1<Fintype.card F) (hsize:Fintype.card F<p-1)
    (f:ZMod p→F) (hf:sound lam f) (hsep:∀ i j,f i=f j→lam i=lam j)
    (e:C) (hne:e≠ -e) (hc:sound (lam (N:=p)) (fun _=>e)) (B:ℝ) (hB:0≤B) :
    lateLaw (2*p) B := by
  classical
  let f2 : ZMod (2*p)→F×C := fun j=>paritySign j • (f (oddPart j), e)
  have hoF:Odd (Fintype.card (F×C)) := by
    rw [Fintype.card_prod]
    exact hFo.mul hCo
  obtain ⟨a,ha⟩ := odd_card_half hoF (f2 0)
  have hq:=WheelClockArithmetic.clock_sound (n:=2*p) (WheelTwiceOddPrime.nonsquare ho)
  let g := liftTag f2 a
  have hg:sound frequencies g := lift_sound f2 a ha (odd_card_double hoF) (signed_sound ho f hf e hc) hq
  have hg0:g (.inl ())=0 := rfl
  have hr (i:ZMod (2*p)) (hi:i≠0) : g (r i)=f2 i := by simp [g,liftTag,r,hi]
  have hsign (i j:ZMod (2*p)) (hij:i.val%2=j.val%2) : paritySign i=paritySign j := by simp [paritySign,hij]
  apply WheelTwiceOddTransfer.from_signed_labels (m:=p) (F:=F) (C:=C)
    hp hF hsize hq g hg hg0 _ _ B hB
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
    change paritySign i • e=paritySign j • e ↔ _
    by_cases hi':i.val%2=0 <;> by_cases hj':j.val%2=0
    <;> simp [paritySign,hi',hj',hne,Ne.symm hne]
    <;> omega

#print axioms signed_sound
#print axioms late_from_label
end WheelTwiceOddGeneric
