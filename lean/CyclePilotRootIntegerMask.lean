import CyclePilotResidueIntegerMask
import CyclePilotSquarefreeAxis

/-! Integer harmonic masks on squarefree odd roots. No reflection symmetry
is needed for the auxiliary mask: 0,±1 carry −2,1,1, while all remaining
reflection pairs carry opposite unit signs. -/
open scoped BigOperators
namespace CyclePilotResidueBlock
open Finset CyclePilotAxis

def exceptional {p : ℕ} (a : ZMod p) : Prop := a=0 ∨ a=1 ∨ a= -1

theorem exceptional_neg {p : ℕ} (a : ZMod p) : exceptional (-a) ↔ exceptional a := by
  simp [exceptional,neg_eq_iff_eq_neg,or_left_comm,or_comm]

def maskBase {p : ℕ} (a : ZMod p) : ℤ :=
  (if a=0 then -2 else 0)+(if a=1 then 1 else 0)+(if a= -1 then 1 else 0)

def maskAnti {p : ℕ} (a : ZMod p) : ℤ :=
  if a=0 ∨ a=1 ∨ a= -1 then 0
  else if a.val<(-a).val then 1 else if (-a).val<a.val then -1 else 0

def primeIntegerMask {p : ℕ} (a : ZMod p) : ℤ := maskBase a+maskAnti a

theorem maskAnti_neg {p : ℕ} (a : ZMod p) : maskAnti (-a) = -maskAnti a := by
  unfold maskAnti
  have he : ((-a)=0 ∨ -a=1 ∨ -a= -1) ↔ (a=0 ∨ a=1 ∨ a= -1) := exceptional_neg a
  simp only [he,neg_neg]
  split_ifs <;> omega

theorem primeIntegerMask_sum {p : ℕ} [NeZero p] : ∑ a : ZMod p, primeIntegerMask a=0 := by
  have hb : ∑ a : ZMod p, maskBase a=0 := by
    simp [maskBase,sum_add_distrib]
  let e : ZMod p ≃ ZMod p := Equiv.neg _
  have ha : (∑ a : ZMod p, maskAnti (-a))=∑ a : ZMod p, maskAnti a := e.sum_comp _
  simp_rw [maskAnti_neg, sum_neg_distrib] at ha
  have ha' : ∑ a : ZMod p, maskAnti a=0 := by omega
  simp [primeIntegerMask,sum_add_distrib,hb,ha']

def SignedPowerTwo (x : ℤ) : Prop := ∃ k : ℕ, x=(2:ℤ)^k ∨ x= -((2:ℤ)^k)

theorem primeIntegerMask_signed {p : ℕ} [NeZero p]
    (hp : Nat.Prime p) (ho : Odd p) (a : ZMod p) :
    SignedPowerTwo (primeIntegerMask a) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hunit : IsUnit (2:ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr ho.coprime_two_left
  have hfix (x : ZMod p) (hx : x= -x) : x=0 := by
    have hh : (2:ZMod p)*x=2*0 := by linear_combination hx
    exact hunit.mul_left_cancel hh
  have hone : (1:ZMod p)≠ -1 := fun h => one_ne_zero (hfix 1 h)
  by_cases hz : a=0
  · subst a
    exact ⟨1,Or.inr (by simp [primeIntegerMask,maskBase,maskAnti,one_ne_zero])⟩
  · by_cases h1 : a=1
    · subst a
      exact ⟨0,Or.inl (by simp [primeIntegerMask,maskBase,maskAnti,one_ne_zero,hone])⟩
    · by_cases hn : a= -1
      · subst a
        exact ⟨0,Or.inl (by simp [primeIntegerMask,maskBase,maskAnti,hone.symm])⟩
      · have hne : a.val≠(-a).val := by
          intro he
          have hh := congrArg (fun n : ℕ => (n:ZMod p)) he
          simp only [ZMod.natCast_zmod_val] at hh
          exact hz (hfix a hh)
        rcases lt_or_gt_of_ne hne with hl|hl
        · exact ⟨0,Or.inl (by simp [primeIntegerMask,maskBase,maskAnti,hz,h1,hn,hl])⟩
        · exact ⟨0,Or.inr (by simp [primeIntegerMask,maskBase,maskAnti,hz,h1,hn,hl,not_lt_of_gt hl])⟩

theorem signedPowerTwo_mul {a b : ℤ} (ha : SignedPowerTwo a) (hb : SignedPowerTwo b) :
    SignedPowerTwo (a*b) := by
  obtain ⟨i,hi|hi⟩ := ha <;> obtain ⟨j,hj|hj⟩ := hb
  all_goals refine ⟨i+j,?_⟩
  all_goals simp [hi,hj,pow_add]

theorem signedPowerTwo_prod {I : Type*} (s : Finset I) (f : I→ℤ)
    (hf : ∀ i∈s,SignedPowerTwo (f i)) : SignedPowerTwo (∏i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact signedPowerTwo_mul (hf i (by simp)) (ih (fun j hj=>hf j (by simp [hj])))

variable {N : ℕ} [NeZero N]

def tensorIntegerMask (x : ∀ i : PrimeAxis N, ZMod i.val) : ℤ :=
  ∏ i, primeIntegerMask (x i)

theorem tensorIntegerMask_fibre_zero (x : ∀ i : PrimeAxis N, ZMod i.val) (i : PrimeAxis N) :
    ∑ y : ZMod i.val, tensorIntegerMask (Function.update x i y)=0 := by
  classical
  have h (y : ZMod i.val) : tensorIntegerMask (Function.update x i y) =
      primeIntegerMask y * ∏ j∈(Finset.univ : Finset (PrimeAxis N)).erase i, primeIntegerMask (x j) := by
    unfold tensorIntegerMask
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [h]
  rw [← sum_mul,primeIntegerMask_sum,zero_mul]

def rootIntegerMask (a : ZMod N) : ℤ := tensorIntegerMask (primeCoordinates a)

theorem rootIntegerMask_fibre_zero (hsq : Squarefree N) (p : ℕ)
    (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
    ∑ l : Fin p, rootIntegerMask (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
  obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
  subst p
  exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
    (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i))
    tensorIntegerMask tensorIntegerMask_fibre_zero i a

theorem rootIntegerMask_signed (ho : Odd N) (a : ZMod N) : SignedPowerTwo (rootIntegerMask a) := by
  unfold rootIntegerMask tensorIntegerMask
  apply signedPowerTwo_prod
  intro i hi
  have hp := primeAxis_prime i
  have hn : i.val≠2 := by
    intro he
    have hd := primeAxis_dvd i
    rw [he] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  exact primeIntegerMask_signed hp (hp.odd_of_ne_two hn) _

/-- The auxiliary integer harmonic mask needs no construction premise
when the root order is odd and squarefree. -/
theorem integer_mask_exists (hsq : Squarefree N) (ho : Odd N) :
    ∃ v : ZMod N→ℤ, (∀ a, SignedPowerTwo (v a)) ∧
      (∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
        ∑ l : Fin p, v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :=
  ⟨rootIntegerMask,rootIntegerMask_signed ho,rootIntegerMask_fibre_zero hsq⟩

theorem finiteUniform_mixed_squarefree_root_lift {M : ℕ}
    [NeZero M] [NeZero (M*N)]
    {F : Type*} [Fintype F] [DecidableEq F] [AddCommGroup F]
    (hN : 1<N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M) (hM5 : 5≤M)
    (hcard : Fintype.card F=N)
    (hcover : ∀ p : ℕ, Nat.Prime p → p∣M*N → p∣N)
    (G H : ZMod N→F)
    (hs : ∀ a, G (-a)=G a)
    (hGinj : ∀ a c, G a=G c → c=a ∨ c= -a) (hHinj : Function.Injective H)
    (hG : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod (M*N),
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/(M*N:ℕ) :=
  finiteUniform_mixed_exponent_lift hN hoN hoM hM5 hcard hcover G H rootIntegerMask
    hs hGinj hHinj (rootIntegerMask_signed hoN) hG hH (rootIntegerMask_fibre_zero hsq)

#print axioms integer_mask_exists
#print axioms finiteUniform_mixed_squarefree_root_lift
#print axioms maskAnti_neg
#print axioms primeIntegerMask_sum
#print axioms primeIntegerMask_signed
#print axioms signedPowerTwo_mul
#print axioms signedPowerTwo_prod
#print axioms tensorIntegerMask_fibre_zero
#print axioms rootIntegerMask_fibre_zero
#print axioms rootIntegerMask_signed
end CyclePilotResidueBlock

