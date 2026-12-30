import CyclePilotCompactEightfoldLift
import CyclePilotDyadicMixedMask
import CyclePilotDyadicMixedPhysicalUAM
/-! Signed-injective ordinary even row tag lifted from compact root data,
and a generic reflected prime-fibre summation identity. -/
noncomputable section
namespace CyclePilotDyadicMixedRegular
open scoped BigOperators
open Finset CyclePilotCompactEightfold CyclePilotResidueBlock CyclePilotMarkedResidue CyclePilotEvenRoot
variable {m : ℕ} [NeZero m] {F : Type*} [AddCommGroup F]

structure RegularData (m : ℕ) (F : Type*) [AddCommGroup F] where
  f : ZMod m→F
  inj : Function.Injective f
  noopp : ∀ a b,f a≠ -f b
  nz : ∀ a,f a≠0
  fibre : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ c,∑ l : Fin p,f (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0

theorem reflected_fibre (f : ZMod m→F) (p : ℕ) (hp : Nat.Prime p) (hd : p∣m)
    (hf : ∀ c,∑ l : Fin p,f (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0) (c : ZMod m) :
    ∑ l : Fin p,f (-(c+(l:ℕ) • ((m/p:ℕ):ZMod m)))=0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have hne : ((p-1:ℕ):ZMod p)≠0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : p-1<p),ZMod.val_zero] at hv
    omega
  have heq (l : Fin p) :
      -(c+(l:ℕ) • ((m/p:ℕ):ZMod m))=
      -c+((((p-1)*(m/p)*l.val):ℕ):ZMod m) := by
    have he : (p-1)*(m/p)*l.val+(m/p)*l.val=m*l.val := by
      calc
        _ = ((p-1)+1)*(m/p)*l.val := by ring
        _ = p*(m/p)*l.val := by rw [show p-1+1=p by omega]
        _ = m*l.val := by rw [mul_comm p, Nat.div_mul_cancel hd]
    have hs := congrArg (fun n : ℕ => (n:ZMod m)) he
    rw [Nat.cast_add,Nat.cast_mul m,ZMod.natCast_self,zero_mul] at hs
    have hs' : ((((p-1)*(m/p)*l.val):ℕ):ZMod m)= -((l:ℕ) • ((m/p:ℕ):ZMod m)) := by
      rw [eq_neg_iff_add_eq_zero,nsmul_eq_mul]
      simpa [Nat.cast_mul,mul_comm] using hs
    rw [hs',neg_add]
  simp_rw [heq]
  rw [CyclePilotDyadicMixedPhysical.fibre_reindex_general hp hd (p-1) hne]
  exact hf (-c)

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] {S : Type*} [AddCommGroup S]
def liftRegular (R : RootData N F S) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N) : RegularData (M*N) ((F×ZMod 3)×ZMod M) := by
  classical
  let b := (M-1)/2
  have hM : M=2*b+1 := by obtain ⟨k,hk⟩ := hoM; dsimp [b]; omega
  let v := rootModMask (N:=N) M
  let w := rootModMask (N:=N) 3
  have hu := rootModMask_unit (N:=N) M hoM
  have hvf := rootModMask_fibre M hoN hsq
  have hwf := rootModMask_fibre 3 hoN hsq
  let A : ZMod (M*N)→F×ZMod M := sineResidue b R.U v
  let W : ZMod (M*N)→ZMod 3 := centeredMask b w
  have hAr : ∀ a,A (-a)=-A a := sineResidue_reflect b hM R.U v R.Ur (rootModMask_reflect M)
  have hAi := sineResidue_injective b R.U v R.Ui hu
  have hWr := centeredMask_reflect b hM w (rootModMask_reflect 3)
  have hW0 : ∀ a:ZMod (M*N),W a≠0 := centeredMask_nonzero b w (fun a=>(rootModMask_unit 3 (by decide) a).ne_zero)
  let f : ZMod (M*N)→(F×ZMod 3)×ZMod M := fun a=>(((A a).1,W a),(A a).2)
  have hn (c d : ZMod (M*N)) : f c≠ -f d := by
    intro he
    have h1 : A c= -A d := Prod.ext (congrArg (fun z : (F×ZMod 3)×ZMod M=>z.1.1) he) (congrArg (fun z : (F×ZMod 3)×ZMod M=>z.2) he)
    have h2 : W c= -W d := congrArg (fun z : (F×ZMod 3)×ZMod M=>z.1.2) he
    exact marked_no_opposite A W hAi hAr hWr hW0 c d (Prod.ext h1 h2)
  refine {
    f := f
    inj := fun c d he=>hAi (Prod.ext (congrArg (fun z : (F×ZMod 3)×ZMod M=>z.1.1) he) (congrArg (fun z : (F×ZMod 3)×ZMod M=>z.2) he))
    noopp := hn
    nz := fun c he=>hn c c (by rw [he,neg_zero])
    fibre := ?_
  }
  intro p hp hd c
  have hAf := sineResidue_fibre b R.U v p (hcover p hp hd)
    (R.Uf p hp (hcover p hp hd)) (hvf p hp (hcover p hp hd)) c
  apply Prod.ext
  · apply Prod.ext
    · simpa [f,Prod.fst_sum] using congrArg Prod.fst hAf
    · simpa [f,Prod.fst_sum,Prod.snd_sum] using centeredMask_fibre b w p (hcover p hp hd) (hwf p hp (hcover p hp hd)) c
  · simpa [f,Prod.snd_sum] using congrArg Prod.snd hAf

#print axioms reflected_fibre
#print axioms liftRegular
end CyclePilotDyadicMixedRegular
