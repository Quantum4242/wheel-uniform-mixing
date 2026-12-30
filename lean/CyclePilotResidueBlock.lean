import CyclePilotOddAxisPhysical

/-! Direct residue-block coordinates for N*M, using only quotient and
remainder and the previously checked single-fibre equivalence. -/

open scoped BigOperators
namespace CyclePilotResidueBlock
open CyclePilotAxis CyclePilotProjection
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]

def embed (a : ZMod N) : ZMod (M*N) := ((M*a.val:ℕ):ZMod (M*N))

theorem embed_natCast (a : ℕ) : embed (M:=M) (a:ZMod N) = ((M*a:ℕ):ZMod (M*N)) := by
  unfold embed
  have h : (a:ZMod N).val ≡ a [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.mul_left' M)

theorem embed_add (a b : ZMod N) : embed (M:=M) (a+b)=embed a+embed b := by
  have h : (a+b).val ≡ a.val+b.val [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [Nat.cast_add, ZMod.natCast_zmod_val]
  have hh : (((M*(a+b).val:ℕ):ZMod (M*N))) = ((M*(a.val+b.val):ℕ):ZMod (M*N)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.mul_left' M)
  unfold embed
  rw [hh]
  push_cast
  ring

theorem embed_zero : embed (M:=M) (0:ZMod N) = 0 := by simp [embed]

theorem embed_neg (a : ZMod N) : embed (M:=M) (-a) = -embed a := by
  have h := embed_add (M:=M) a (-a)
  rw [add_neg_cancel, embed_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

noncomputable def blockEquiv (M N : ℕ) [NeZero M] [NeZero N] [NeZero (M*N)] :
    Fin M × ZMod N ≃ ZMod (M*N) :=
  (Equiv.prodCongr (Equiv.refl _) (finResidue N).symm).trans (fibreEquiv N M)

theorem finResidue_symm_val (a : ZMod N) : ((finResidue N).symm a : ℕ)=a.val := by
  have h : finResidue N ((finResidue N).symm a)=a := Equiv.apply_symm_apply _ _
  rw [finResidue_apply] at h
  have hh := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt ((finResidue N).symm a).isLt] using hh

theorem blockEquiv_apply (r : Fin M) (a : ZMod N) :
    blockEquiv M N (r,a) = (r.val:ZMod (M*N)) + embed a := by
  change fibreEquiv N M (r,(finResidue N).symm a) = _
  rw [fibreEquiv_apply, finResidue_symm_val, nsmul_eq_mul]
  unfold embed
  push_cast
  ring

/-- A prime-fibre shift fixes the low residue block and shifts the
high coordinate by the ordinary root-order prime shift. -/
theorem blockEquiv_prime_shift (r : Fin M) (a : ZMod N) (p : ℕ) (hp : p∣N) (l : ℕ) :
    blockEquiv M N (r,a) + l • (((M*N)/p:ℕ):ZMod (M*N)) =
      blockEquiv M N (r,a+l • ((N/p:ℕ):ZMod N)) := by
  have hdiv : M*N/p=M*(N/p) := Nat.mul_div_assoc M hp
  rw [blockEquiv_apply, blockEquiv_apply, embed_add, hdiv]
  have hh : l • ((N/p:ℕ):ZMod N) = ((l*(N/p):ℕ):ZMod N) := by
    simp [nsmul_eq_mul]
  rw [hh, embed_natCast]
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

def mirrorResidue (r : Fin M) : Fin M :=
  ⟨if r.val=0 then 0 else M-r.val, by split <;> omega⟩

def mirrorHigh (r : Fin M) (a : ZMod N) : ZMod N :=
  if r.val=0 then -a else -a-1

theorem mirrorResidue_val_pos (r : Fin M) (h : r.val≠0) :
    (mirrorResidue r).val=M-r.val := by simp [mirrorResidue,h]

theorem blockEquiv_mirror (r : Fin M) (a : ZMod N) :
    blockEquiv M N (mirrorResidue r,mirrorHigh r a) = -blockEquiv M N (r,a) := by
  rw [blockEquiv_apply,blockEquiv_apply]
  by_cases hr : r.val=0
  · have hh : (mirrorResidue r).val=0 := by simp [mirrorResidue,hr]
    simp [hh,hr,mirrorHigh,embed_neg]
  · rw [mirrorResidue_val_pos r hr,Nat.cast_sub r.isLt.le]
    have hh : mirrorHigh r a = -a + -(1:ZMod N) := by simp [mirrorHigh,hr,sub_eq_add_neg]
    rw [hh,embed_add,embed_neg,embed_neg]
    have h1 : embed (M:=M) (1:ZMod N) = (M:ZMod (M*N)) := by
      simpa using (embed_natCast (M:=M) (N:=N) 1)
    rw [h1]
    abel

#print axioms embed_natCast
#print axioms embed_add
#print axioms embed_neg
#print axioms blockEquiv
#print axioms blockEquiv_apply
#print axioms blockEquiv_prime_shift
#print axioms blockEquiv_mirror
end CyclePilotResidueBlock

