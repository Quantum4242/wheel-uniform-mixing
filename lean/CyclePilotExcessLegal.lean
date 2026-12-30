import CyclePilotExcessGeometry
import CyclePilotResiduePhysical
import CyclePilotWordExpectation

/-! Arbitrary independent harmonic noncentral blocks; only the central
block must be reflected. This is the spectral legality interface for
finite shared-pool excess laws. -/
noncomputable section
namespace CyclePilotExcessGeometry
open scoped BigOperators
open Finset CyclePilotResidueBlock CyclePilotAxis CyclePilotProjection
open CyclePilotCorrelation CyclePilotPhaseCriterion
open CyclePilotCharacterWindow CyclePilotWordExpectation
variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]

def RootHarmonic {A : Type*} [AddCommGroup A] (f : ZMod N→A) : Prop :=
  ∀ r : ℕ,r.Prime → r∣N → ∀ x,∑ l : Fin r,f (x+(l:ℕ) • ((N/r:ℕ):ZMod N))=0

def canonBlock (b : ℕ) (r : Fin M) (a : ZMod N) : Fin M×ZMod N :=
  if r.val≤b then (r,a) else (mirrorResidue r,mirrorHigh r a)

def canonPair (b : ℕ) (x : ZMod (M*N)) : Fin M×ZMod N :=
    let z := (blockEquiv M N).symm x
    canonBlock b z.1 z.2

theorem canonPair_block (b : ℕ) (r : Fin M) (a : ZMod N) :
    canonPair b (blockEquiv M N (r,a))=canonBlock b r a := by simp [canonPair]

theorem canonPair_side (b : ℕ) (x : ZMod (M*N)) :
    blockEquiv M N (canonPair b x)=x ∨ blockEquiv M N (canonPair b x)= -x := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [canonPair_block,canonBlock]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (blockEquiv_mirror r a)

theorem canonPair_low (b : ℕ) (x : ZMod (M*N)) :
    ((canonPair b x).1.val:ZMod M)=low x ∨ ((canonPair b x).1.val:ZMod M)= -low x := by
  rcases canonPair_side b x with h|h
  · exact Or.inl ((low_block _ _).symm.trans (congrArg low h))
  · exact Or.inr ((low_block _ _).symm.trans ((congrArg low h).trans (map_neg low x)))

theorem canonPair_zero_iff (b : ℕ) (x : ZMod (M*N)) :
    (canonPair b x).1.val=0 ↔ low x=0 := by
  rcases canonPair_low b x with h|h
  · rw [←h]
    constructor
    · intro he; rw [he,Nat.cast_zero]
    · intro he
      have hh := congrArg ZMod.val he
      simpa [ZMod.val_natCast_of_lt (canonPair b x).1.isLt] using hh
  · rw [←neg_eq_zero,←h]
    constructor
    · intro he; rw [he,Nat.cast_zero]
    · intro he
      have hh := congrArg ZMod.val he
      simpa [ZMod.val_natCast_of_lt (canonPair b x).1.isLt] using hh

theorem canonPair_bound (b : ℕ) (hM : M=2*b+1) (x : ZMod (M*N)) :
    (canonPair b x).1.val≤b := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [canonPair_block,canonBlock]
  by_cases h:r.val≤b
  · simp [h]
  · have hr : r.val≠0 := by omega
    rw [if_neg h,mirrorResidue_val_pos r hr]
    omega

theorem canonPair_rep_eq (b : ℕ) (hM : M=2*b+1) (x y : ZMod (M*N)) :
    (canonPair b x).1=(canonPair b y).1 ↔ low x=low y ∨ low x= -low y := by
  have hx := canonPair_low b x
  have hy := canonPair_low b y
  have hb := canonPair_bound b hM x
  have hc := canonPair_bound b hM y
  constructor
  · intro he
    have hh := congrArg (fun r : Fin M=>(r.val:ZMod M)) he
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      rw [hx,hy] at hh
    · exact Or.inl hh
    · exact Or.inr hh
    · exact Or.inr (by simpa using congrArg Neg.neg hh)
    · exact Or.inl (neg_injective hh)
  · intro he
    have hh : ((canonPair b x).1.val:ZMod M)=((canonPair b y).1.val:ZMod M) ∨
        ((canonPair b x).1.val:ZMod M)= -((canonPair b y).1.val:ZMod M) := by
      rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases he with he|he <;>
        rw [hx,hy,he] <;> simp
    apply Fin.ext
    rcases hh with hh|hh
    · have hv := congrArg ZMod.val hh
      rwa [ZMod.val_natCast_of_lt (canonPair b x).1.isLt,ZMod.val_natCast_of_lt (canonPair b y).1.isLt] at hv
    · have hh' : (((canonPair b x).1.val+(canonPair b y).1.val:ℕ):ZMod M)=0 := by
        rw [Nat.cast_add,hh,neg_add_cancel]
      have hv := congrArg ZMod.val hh'
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
      omega

theorem canonPair_eq_reflected (b : ℕ) (x y : ZMod (M*N))
    (h : canonPair b x=canonPair b y) : x=y ∨ x= -y := by
  rcases canonPair_side b x with hx|hx <;> rcases canonPair_side b y with hy|hy
  · exact Or.inl (hx.symm.trans ((congrArg _ h).trans hy))
  · exact Or.inr (hx.symm.trans ((congrArg _ h).trans hy))
  · exact Or.inr (by simpa using congrArg Neg.neg (hx.symm.trans ((congrArg _ h).trans hy)))
  · exact Or.inl (neg_injective (hx.symm.trans ((congrArg _ h).trans hy)))

theorem canonPair_reflect_noncentral (b : ℕ) (hM : M=2*b+1)
    (x : ZMod (M*N)) (hx : low x≠0) : canonPair b (-x)=canonPair b x := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  rw [low_block] at hx
  have hr : r.val≠0 := fun h=>hx (by rw [h,Nat.cast_zero])
  have hm := mirrorResidue_val_pos r hr
  rw [←blockEquiv_mirror,canonPair_block,canonPair_block,canonBlock,canonBlock]
  by_cases h:r.val≤b
  · rw [if_pos h,if_neg (by omega : ¬(mirrorResidue r).val≤b),mirrorResidue_involutive,mirrorHigh_involutive]
  · rw [if_neg h,if_pos (by omega : (mirrorResidue r).val≤b)]

def foldBlock {A : Type*} (b : ℕ) (F : Fin M→ZMod N→A) (x : ZMod (M*N)) : A :=
    F (canonPair b x).1 (canonPair b x).2

theorem foldBlock_reflect {A : Type*} (b : ℕ) (hM : M=2*b+1)
    (F : Fin M→ZMod N→A) (hF : ∀ r, r.val=0→∀ a,F r (-a)=F r a)
    (x : ZMod (M*N)) : foldBlock b F (-x)=foldBlock b F x := by
  by_cases hx : low x=0
  · obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
    rw [low_block] at hx
    have hr := congrArg ZMod.val hx
    rw [ZMod.val_natCast_of_lt r.isLt,ZMod.val_zero] at hr
    have hm : mirrorResidue r=r := by apply Fin.ext; simp [mirrorResidue,hr]
    unfold foldBlock
    rw [←blockEquiv_mirror,canonPair_block,canonPair_block,hm]
    simp [canonBlock,hr,mirrorHigh,hF r hr]
  · unfold foldBlock
    rw [canonPair_reflect_noncentral b hM x hx]

theorem foldBlock_fibre {A : Type*} [AddCommGroup A] (b : ℕ)
    (F : Fin M→ZMod N→A) (hF : ∀ r,RootHarmonic (F r))
    (p : ℕ) (hp : p.Prime) (hd : p∣N) (x : ZMod (M*N)) :
    ∑ l : Fin p,foldBlock b F (x+(l:ℕ) • (((M*N)/p:ℕ):ZMod (M*N)))=0 := by
  obtain ⟨⟨r,a⟩,rfl⟩ := (blockEquiv M N).surjective x
  simp_rw [foldBlock,blockEquiv_prime_shift r a p hd,canonPair_block,canonBlock]
  by_cases h:r.val≤b
  · simpa [h] using hF r p hp hd a
  · have hr : r.val≠0 := by omega
    have hm (l : Fin p) : mirrorHigh r (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=
        mirrorHigh r a-(l:ℕ) • ((N/p:ℕ):ZMod N) := by simp [mirrorHigh,hr] <;> abel
    simp_rw [if_neg h,hm]
    exact neg_shift_fibre_zero p _ _ (hF (mirrorResidue r) p hp hd) _

theorem foldBlock_legal (b : ℕ) (hM : M=2*b+1) (hN : 1<N) (hoN : Odd N)
    (hcover : ∀ p : ℕ,p.Prime→p∣M*N→p∣N)
    (F : Fin M→ZMod N→Additive Circle)
    (hF0 : ∀ r,r.val=0→∀ a,F r (-a)=F r a) (hF : ∀ r,RootHarmonic (F r)) :
    legal lam (fun x : ZMod (M*N)=>(foldBlock b F x).toMul) := by
  have hoM : Odd M := ⟨b,by omega⟩
  have hMN : 1<M*N := by nlinarith [NeZero.pos M]
  intro w hw
  have hsound : sound lam (foldBlock b F) := by
    intro v hv
    apply (real_relation_all_orders_iff hMN _).mpr ⟨foldBlock_reflect b hM F hF0,
      fun p hp hd x=>foldBlock_fibre b F hF p hp (hcover p hp hd) x,
      fun x hx=>False.elim (odd_eigenvalue_ne_zero (hoM.mul hoN) x hx)⟩ v
    simp_rw [eigenvalue_real]
    exact_mod_cast hv
  have ht := congrArg Additive.toMul (hsound w hw)
  change (tag (fun x=>Additive.ofMul ((foldBlock b F x).toMul)) w).toMul=1 at ht
  rwa [tag_phase] at ht

#print axioms canonPair_rep_eq
#print axioms canonPair_eq_reflected
#print axioms canonPair_reflect_noncentral
#print axioms foldBlock_fibre
#print axioms foldBlock_legal
end CyclePilotExcessGeometry
