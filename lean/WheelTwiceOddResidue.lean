import WheelTwiceOddGeneric
import WheelOddFamilies

noncomputable section
namespace WheelTwiceOddResidue
open scoped BigOperators
open Finset CyclePilotCharacterWindow CyclePilotCorrelation WheelOddFamilies
open CyclePilotProjection CyclePilotAxis CyclePilotRadical CyclePilotResidueBlock CyclePilotFullRootLabel
set_option maxHeartbeats 1200000

/-- Transfer the complete (unpunctured) radial label to a twice-odd wheel.
This generalizes the prime construction; the charge can be any legal
constant in an odd finite group. -/
theorem residue_late {M N:ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] [NeZero (2*(M*N))]
    {F C:Type} [Fintype F] [DecidableEq F] [AddCommGroup F] [Fintype C] [DecidableEq C] [AddCommGroup C]
    (hN:1<N) (hoN:Odd N) (hoM:Odd M) (hM5:5≤M) (hsq:Squarefree N)
    (hoF:Odd (Fintype.card F)) (hF:1<Fintype.card F)
    (hcover:∀ p:ℕ,Nat.Prime p→p∣M*N→p∣N)
    (G H:ZMod N→F) (hs:∀ a,G (-a)=G a)
    (hGinj:∀ a c,G a=G c→c=a∨c= -a) (hHinj:Function.Injective H)
    (hG:∀ p:ℕ,Nat.Prime p→p∣N→∀ a,∑ l:Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH:∀ p:ℕ,Nat.Prime p→p∣N→∀ a,∑ l:Fin p,H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (L b:ℕ) [NeZero L] (hMb:M=2*b+1) (hL:Odd L) (hbL:b<L)
    (hbudget:Fintype.card F*L<M*N-1)
    (hCo:Odd (Fintype.card C)) (e:C) (hne:e≠ -e) (hc:sound (lam (N:=M*N)) (fun _=>e))
    (B:ℝ) (hB:0≤B) : lateLaw (2*(M*N)) B := by
  classical
  let v : ZMod N→ZMod L := fun a=>(rootIntegerMask a:ℤ)
  have hu (a:ZMod N) : IsUnit (v a) := signed_power_two_unit hL _ (rootIntegerMask_signed hoN a)
  have hv (p:ℕ) (hp:Nat.Prime p) (hd:p∣N) (a:ZMod N) :
      ∑ l:Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    have h := congrArg (fun x:ℤ=>(x:ZMod L)) (rootIntegerMask_fibre_zero hsq p hp hd a)
    simpa only [v,Int.cast_sum,Int.cast_zero] using h
  let f : ZMod (M*N)→F×ZMod L := residueLabel b G H v
  have hcard:Fintype.card (F×ZMod L)=Fintype.card F*L := by simp [ZMod.card]
  have ho:Odd (M*N) := hoM.mul hoN
  have hm:3≤M*N := by nlinarith
  have hf : sound lam f := by
    intro w hw
    apply real_relation_all_orders (by omega:1<M*N) w f _ (residueLabel_reflect b hMb G H v hs)
    · intro p hp hd j
      have hd' := hcover p hp hd
      exact residueLabel_fibre_zero b G H v p hd' (hG p hp hd') (hH p hp hd') (hv p hp hd') j
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero ho j hj)
    · simp only [freq] at hw
      simp only [eigenvalue_real]
      exact_mod_cast hw
  have hsep (i j:ZMod (M*N)) (he:f i=f j) : lam i=lam j := by
    rcases residueLabel_separates b hMb hbL G H v hs hGinj hHinj hu i j he with h|h
    · rw [h]
    · rw [h,lam_neg]
  exact WheelTwiceOddGeneric.late_from_label hm ho
    (by rw [hcard]; exact hoF.mul hL) hCo
    (by rw [hcard]; have h:=NeZero.pos L; nlinarith)
    (by rwa [hcard]) f hf hsep e hne hc B hB

#print axioms residue_late
end WheelTwiceOddResidue
