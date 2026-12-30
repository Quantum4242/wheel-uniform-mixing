import CyclePilotSignedResidueSine
import CyclePilotResidueIntegerMask
import CyclePilotRadicalArithmetic
/-! Reflection-even harmonic unit marker for every odd mixed order,
obtained from the squarefree root through independent residue blocks. -/
noncomputable section
namespace CyclePilotDyadicMixedMask
open scoped BigOperators
open Finset CyclePilotResidueBlock CyclePilotEvenRoot CyclePilotRadical
variable {M N R : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] [NeZero R]

structure Mask (m R : ℕ) where
  f : ZMod m→ZMod R
  unit : ∀ c,IsUnit (f c)
  reflect : ∀ c,f (-c)=f c
  fibre : ∀ p : ℕ,Nat.Prime p → p∣m → ∀ c,∑ l : Fin p,f (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0

def lift (b : ℕ) (v : ZMod N→ZMod R) (x : ZMod (M*N)) : ZMod R :=
  let z := (blockEquiv M N).symm x
  v (centeredHigh b z.1 z.2)
theorem lift_block (b : ℕ) (v : ZMod N→ZMod R) (r : Fin M) (a : ZMod N) :
    lift b v (blockEquiv M N (r,a))=v (centeredHigh b r a) := by simp [lift]

theorem lift_reflect (b : ℕ) (hM : M=2*b+1) (v : ZMod N→ZMod R)
    (hr : ∀ a,v (-a)=v a) (x : ZMod (M*N)) : lift b v (-x)=lift b v x := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [← blockEquiv_mirror,lift_block,lift_block,centeredHigh_mirror b hM,hr]

theorem lift_fibre (b : ℕ) (v : ZMod N→ZMod R) (p : ℕ) (hp : p∣N)
    (hv : ∀ a,∑ l : Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (x : ZMod (M*N)) :
    ∑ l : Fin p,lift b v (x+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  simp_rw [blockEquiv_prime_shift r a p hp,lift_block]
  have hc (l : Fin p) :
      centeredHigh b r (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=
      centeredHigh b r a+(l:ℕ) • ((N/p:ℕ):ZMod N) := by
    unfold centeredHigh
    split_ifs <;> abel
  simp_rw [hc]
  exact hv _

def rootLift (hoM : Odd M) (hoN : Odd N) (hsq : Squarefree N) (hoR : Odd R)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N) : Mask (M*N) R := by
  let b := (M-1)/2
  have hb : M=2*b+1 := by obtain ⟨u,hu⟩ := hoM; dsimp [b]; omega
  let v := rootModMask (N:=N) R
  exact {
    f := lift b v
    unit := fun x => rootModMask_unit R hoR _
    reflect := lift_reflect b (by omega) v (rootModMask_reflect R)
    fibre := fun p hp hd c => lift_fibre b v p (hcover p hp hd) (rootModMask_fibre R hoN hsq p hp (hcover p hp hd)) c
  }

variable {m : ℕ} [NeZero m]
def allMask (ho : Odd m) (hoR : Odd R) : Mask m R := by
  letI : NeZero (radical m) := ⟨by
    intro hz
    have hh := excess_mul_radical m
    rw [hz,mul_zero] at hh
    exact NeZero.ne m hh.symm⟩
  letI : NeZero (excess m) := ⟨by
    have hh := excess_mul_radical m
    intro he
    rw [he,zero_mul] at hh
    exact NeZero.ne m hh.symm⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [excess_mul_radical]; exact NeZero.ne m⟩
  have hcover (p : ℕ) (hp : Nat.Prime p) (hd : p∣excess m*radical m) : p∣radical m := by
    rw [excess_mul_radical] at hd
    exact radical_prime_cover (NeZero.ne m) hp hd
  have hh := rootLift (M:=excess m) (N:=radical m) (excess_odd ho) (radical_odd ho) (radical_squarefree m) hoR hcover
  exact cast (congrArg (fun u : ℕ => Mask u R) (excess_mul_radical m)) hh

theorem product_fibre (W : Mask m R) (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (j : ℕ) (c : ZMod m) :
    ∑ l : Fin p,(j:ZMod R)*W.f (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0 := by
  rw [← mul_sum,W.fibre p hp hd,mul_zero]
theorem product_reflected_fibre (W : Mask m R) (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (j : ℕ) (c : ZMod m) :
    ∑ l : Fin p,(j:ZMod R)*W.f (-(c+(l:ℕ) • ((m/p:ℕ):ZMod m)))=0 := by
  simp_rw [W.reflect]
  exact product_fibre W p hp hd j c
theorem product_injective (W : Mask m R) (i j : ℕ) (hi : i<R) (hj : j<R) (c : ZMod m)
    (he : (i:ZMod R)*W.f c=(j:ZMod R)*W.f c) : i=j := by
  have hh : (i:ZMod R)=(j:ZMod R) := (W.unit c).mul_right_cancel he
  have hv := congrArg ZMod.val hh
  simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using hv
theorem product_nonzero (W : Mask m R) (i : ℕ) (hi : 0 < i) (hiR : i<R) (c : ZMod m) :
    (i:ZMod R)*W.f c≠0 := by
  intro he
  have h0 := product_injective W i 0 hiR (NeZero.pos R) c (by simpa using he)
  omega

#print axioms lift_reflect
#print axioms lift_fibre
#print axioms allMask
#print axioms product_injective
end CyclePilotDyadicMixedMask
