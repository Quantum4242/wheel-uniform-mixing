import CyclePilotHighClass
open scoped BigOperators
/-! Pack arbitrary many quarter rows using three disjoint regular classes
and a single harmonic auxiliary marker. -/
noncomputable section
namespace CyclePilotHighClass
open Finset CyclePilotDyadicMixedMask
open CyclePilotSixteenRows
variable {a m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]
variable (B : HighRows m A)
local notation "t" => (2^a)
local notation "k" => (t/2-1)
local notation "G" => (A×ZMod k)
variable [NeZero (2^a/2-1)]
variable (W : Mask m (2^a/2-1))

def eCode (j : ℕ) : Fin 3 := ⟨(j-2)%3,Nat.mod_lt _ (by decide)⟩
def eBucket (j : ℕ) : ℕ := if j≤1 then 0 else (j-2)/3+1
def oCode (j : ℕ) : Fin 3 := ⟨j%3,Nat.mod_lt _ (by decide)⟩
def oBucket (j : ℕ) : ℕ := j/3

theorem eCode_zero : eCode 1=0 := by decide
theorem eBucket_zero {j : ℕ} (hj : 0 < j) (h : eBucket j=0) : j=1 := by
  unfold eBucket at h
  split_ifs at h <;> omega
theorem eCode_bucket_inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hc : eCode i=eCode j) (hb : eBucket i=eBucket j) : i=j := by
  have hh := congrArg Fin.val hc
  change (i-2)%3=(j-2)%3 at hh
  unfold eBucket at hb
  split_ifs at hb <;> omega
theorem oCode_bucket_inj {i j : ℕ}
    (hc : oCode i=oCode j) (hb : oBucket i=oBucket j) : i=j := by
  have hh := congrArg Fin.val hc
  change i%3=j%3 at hh
  unfold oBucket at hb
  omega

theorem eBucket_bound {u j : ℕ} (ht : 8≤u) (hu : u%2=0) (hj : j < u) : eBucket j < u/2-1 := by
  unfold eBucket
  split_ifs <;> omega
private theorem t_even {a : ℕ} (ht : 8≤(2:ℕ)^a) : (2^a)%2=0 := by
  cases a with
  | zero => norm_num at ht
  | succ a => rw [pow_succ]; omega
theorem oBucket_bound {u j : ℕ} (ht : 8≤u) (hj : j < u) : oBucket j < u/2-1 := by
  unfold oBucket
  omega

def regPair (j : Fin 3) (b : ℕ) (x : ZMod m) : G :=
  (B.reg j x,(b:ZMod k)*W.f x)
def evenTag (i : ℕ) (x : ZMod m) : G :=
  if i=0 then (B.C x,0)
  else if i=2*t then (B.S x,0)
  else regPair B W (eCode (i/2)) (eBucket (i/2)) x
def oddTag (i : ℕ) (x : ZMod m) : G :=
  regPair B W (oCode (i/2)) (oBucket (i/2)) x
def base (i : ℕ) (x : ZMod m) : G×G :=
  if i%2=0 then (evenTag B W i x,0) else (0,oddTag B W i x)

theorem regPair_eq (j l : Fin 3) (b c : ℕ) (hb : b < k) (hc : c < k)
    (x y : ZMod m) (he : regPair B W j b x=regPair B W l c y) :
    j=l ∧ b=c ∧ x=y := by
  obtain ⟨hjl,hxy⟩ := B.reg_eq j l x y (congrArg Prod.fst he)
  subst y
  exact ⟨hjl,product_injective W b c hb hc x (congrArg Prod.snd he),rfl⟩
theorem regPair_neg (j l : Fin 3) (b c : ℕ) (x y : ZMod m) :
    regPair B W j b x≠ -regPair B W l c y := fun he=> B.reg_neg j l x y (congrArg Prod.fst he)
theorem regPair_nonzero (j : Fin 3) (b : ℕ) (x : ZMod m) :
    regPair B W j b x≠0 := by
  intro he
  exact regPair_neg B W j j b b x x (by rw [he,neg_zero])

theorem eReg_C (ht : 8≤t) (j : ℕ) (hj : 0 < j) (hj' : j < t) (x y : ZMod m) :
    (B.C x,0) ≠ regPair B W (eCode j) (eBucket j) y ∧
    (B.C x,0) ≠ -regPair B W (eCode j) (eBucket j) y := by
  have hb : eBucket j < k := eBucket_bound ht (t_even ht) hj'
  have hy (h : (eBucket j:ZMod k)*W.f y=0) : j=1 := by
    by_cases he : eBucket j=0
    · exact eBucket_zero hj he
    · exact False.elim (product_nonzero W _ (by omega) hb y h)
  constructor
  · intro he
    have hj1 := hy (congrArg Prod.snd he).symm
    subst j
    exact (B.CR x y).1 (by simpa [regPair,eCode_zero,B.reg0] using congrArg Prod.fst he)
  · intro he
    have h := congrArg Prod.snd he
    have hz : (eBucket j:ZMod k)*W.f y=0 := by simpa [regPair] using congrArg Neg.neg h.symm
    have hj1 := hy hz
    subst j
    exact (B.CR x y).2 (by simpa [regPair,eCode_zero,B.reg0] using congrArg Prod.fst he)

theorem eReg_S (ht : 8≤t) (j : ℕ) (hj : 0 < j) (hj' : j < t) (x y : ZMod m) :
    (B.S x,0) ≠ regPair B W (eCode j) (eBucket j) y ∧
    (B.S x,0) ≠ -regPair B W (eCode j) (eBucket j) y := by
  have hb : eBucket j < k := eBucket_bound ht (t_even ht) hj'
  have hy (h : (eBucket j:ZMod k)*W.f y=0) : j=1 := by
    by_cases he : eBucket j=0
    · exact eBucket_zero hj he
    · exact False.elim (product_nonzero W _ (by omega) hb y h)
  constructor
  · intro he
    have hj1 := hy (congrArg Prod.snd he).symm
    subst j
    exact B.RS y x (by simpa [regPair,eCode_zero,B.reg0] using (congrArg Prod.fst he).symm)
  · intro he
    have h := congrArg Prod.snd he
    have hz : (eBucket j:ZMod k)*W.f y=0 := by simpa [regPair] using congrArg Neg.neg h.symm
    have hj1 := hy hz
    subst j
    exact RSn B.toRows y x
      (by simpa [regPair,eCode_zero,B.reg0] using (congrArg Neg.neg (congrArg Prod.fst he)).symm)

theorem even_eq (ht : 8≤t) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hie : i%2=0) (hje : j%2=0) (x y : ZMod m)
    (he : evenTag B W i x=evenTag B W j y) : i=j ∧ (x=y ∨ (i=0 ∧ x=-y)) := by
  have hf := congrArg Prod.fst he
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · subst i; subst j
    have hh := B.Ce x y (by simpa [evenTag] using hf)
    exact ⟨rfl,hh.elim Or.inl (fun h=>Or.inr ⟨rfl,h⟩)⟩
  · subst i
    by_cases hj1 : j=2*t
    · exact False.elim (B.CS x y (by simpa [evenTag,hj0,hj1] using hf))
    · exact False.elim ((eReg_C B W ht (j/2) (by omega) (by omega) x y).1
        (by simpa [evenTag,hj0,hj1] using he))
  · subst j
    by_cases hi1 : i=2*t
    · exact False.elim (B.CS y x (by simpa [evenTag,hi0,hi1] using hf.symm))
    · exact False.elim ((eReg_C B W ht (i/2) (by omega) (by omega) y x).1
        (by simpa [evenTag,hi0,hi1] using he.symm))
  · by_cases hi1 : i=2*t <;> by_cases hj1 : j=2*t
    · exact ⟨hi1.trans hj1.symm,Or.inl (B.Si (by simpa [evenTag,hi0,hj0,hi1,hj1] using hf))⟩
    · exact False.elim ((eReg_S B W ht (j/2) (by omega) (by omega) x y).1
        (by simpa [evenTag,hi0,hj0,hi1,hj1] using he))
    · exact False.elim ((eReg_S B W ht (i/2) (by omega) (by omega) y x).1
        (by simpa [evenTag,hi0,hj0,hi1,hj1] using he.symm))
    · obtain ⟨hc,hb,hxy⟩ := regPair_eq B W _ _ _ _
        (eBucket_bound ht (t_even ht) (by omega : i/2 < t)) (eBucket_bound ht (t_even ht) (by omega : j/2 < t)) x y
        (by simpa [evenTag,hi0,hj0,hi1,hj1] using he)
      have hij := eCode_bucket_inj (by omega : 0 < i/2) (by omega : 0 < j/2) hc hb
      exact ⟨by omega,Or.inl hxy⟩

theorem even_neg_eq (ht : 8≤t) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hie : i%2=0) (hje : j%2=0) (x y : ZMod m)
    (he : evenTag B W i x= -evenTag B W j y) : i=j ∧ i=2*t ∧ x=-y := by
  have hf := congrArg Prod.fst he
  have hes : evenTag B W j y= -evenTag B W i x := by rw [he,neg_neg]
  by_cases hi0 : i=0 <;> by_cases hj0 : j=0
  · subst i; subst j
    exact False.elim (B.Cn x y (by simpa [evenTag] using hf))
  · subst i
    by_cases hj1 : j=2*t
    · exact False.elim (CSn B.toRows x y (by simpa [evenTag,hj0,hj1] using hf))
    · exact False.elim ((eReg_C B W ht (j/2) (by omega) (by omega) x y).2
        (by simpa [evenTag,hj0,hj1] using he))
  · subst j
    by_cases hi1 : i=2*t
    · exact False.elim (CSn B.toRows y x (by simpa [evenTag,hi0,hi1] using congrArg Prod.fst hes))
    · exact False.elim ((eReg_C B W ht (i/2) (by omega) (by omega) y x).2
        (by simpa [evenTag,hi0,hi1] using hes))
  · by_cases hi1 : i=2*t <;> by_cases hj1 : j=2*t
    · refine ⟨hi1.trans hj1.symm,hi1,?_⟩
      apply B.Si
      rw [B.Sr]
      simpa [evenTag,hi0,hj0,hi1,hj1] using hf
    · exact False.elim ((eReg_S B W ht (j/2) (by omega) (by omega) x y).2
        (by simpa [evenTag,hi0,hj0,hi1,hj1] using he))
    · exact False.elim ((eReg_S B W ht (i/2) (by omega) (by omega) y x).2
        (by simpa [evenTag,hi0,hj0,hi1,hj1] using hes))
    · exact False.elim (regPair_neg B W (eCode (i/2)) (eCode (j/2)) (eBucket (i/2)) (eBucket (j/2)) x y
        (by simpa [evenTag,hi0,hj0,hi1,hj1] using he))

theorem odd_eq (ht : 8≤t) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t)
    (hio : i%2≠0) (hjo : j%2≠0) (x y : ZMod m)
    (he : oddTag B W i x=oddTag B W j y) : i=j ∧ x=y := by
  obtain ⟨hc,hb,hxy⟩ := regPair_eq B W _ _ _ _
    (oBucket_bound ht (by omega : i/2 < t)) (oBucket_bound ht (by omega : j/2 < t)) x y he
  have hij := oCode_bucket_inj hc hb
  exact ⟨by omega,hxy⟩
theorem odd_ne_neg (i j : ℕ) (x y : ZMod m) : oddTag B W i x≠ -oddTag B W j y :=
  regPair_neg B W _ _ _ _ x y

theorem base_eq (ht : 8≤t) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t) (hp : i%2=j%2)
    (x y : ZMod m) (he : base B W i x=base B W j y) : i=j ∧ (x=y ∨ (i=0 ∧ x=-y)) := by
  by_cases hie : i%2=0
  · have hje := hp.symm.trans hie
    exact even_eq B W ht i j hi hj hie hje x y (by simpa [base,hie,hje] using congrArg Prod.fst he)
  · have hje : j%2≠0 := fun hh => hie (hp.trans hh)
    obtain ⟨hh,hc⟩ := odd_eq B W ht i j hi hj hie hje x y (by simpa [base,hie,hje] using congrArg Prod.snd he)
    exact ⟨hh,Or.inl hc⟩
theorem base_neg_eq (ht : 8≤t) (i j : ℕ) (hi : i≤2*t) (hj : j≤2*t) (hp : i%2=j%2)
    (x y : ZMod m) (he : base B W i x= -base B W j y) : i=j ∧ i=2*t ∧ x=-y := by
  by_cases hie : i%2=0
  · have hje := hp.symm.trans hie
    exact even_neg_eq B W ht i j hi hj hie hje x y (by simpa [base,hie,hje] using congrArg Prod.fst he)
  · have hje : j%2≠0 := fun hh => hie (hp.trans hh)
    exact False.elim (odd_ne_neg B W i j x y (by simpa [base,hie,hje] using congrArg Prod.snd he))
theorem base_zero (ht : 8≤t) (i : ℕ) (hi : i≤2*t) (x : ZMod m) :
    base B W i x=0 ↔ i=2*t ∧ x=0 := by
  constructor
  · intro he
    have h := base_neg_eq B W ht i i hi hi rfl x x (by rw [he,neg_zero])
    obtain ⟨_,hi1,_⟩ := h
    have hs : B.S x=0 := by
      have h0 : i≠0 := by omega
      have hie : i%2=0 := by omega
      simpa [base,evenTag,h0,hi1,hie] using congrArg Prod.fst (congrArg Prod.fst he)
    exact ⟨hi1,B.Si (hs.trans B.S0.symm)⟩
  · rintro ⟨rfl,rfl⟩
    have ht0 : 2*t≠0 := by omega
    have he : (2*t)%2=0 := by omega
    simp [base,evenTag,ht0,he,B.S0]

theorem regPair_fibre (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (j : Fin 3) (b : ℕ) (x : ZMod m) :
    ∑ l : Fin p,regPair B W j b (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0 := by
  apply Prod.ext
  · simpa [regPair,Prod.fst_sum] using B.reg_fibre j p hp hd x
  · simpa [regPair,Prod.snd_sum] using product_fibre W p hp hd b x
theorem even_fibre (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (i : ℕ) (x : ZMod m) :
    ∑ l : Fin p,evenTag B W i (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0 := by
  by_cases hi0 : i=0
  · apply Prod.ext
    · simpa [evenTag,hi0,Prod.fst_sum] using B.Cf p hp hd x
    · simp [evenTag,hi0,Prod.snd_sum]
  · by_cases hi1 : i=2*t
    · apply Prod.ext
      · simpa [evenTag,hi0,hi1,Prod.fst_sum] using B.Sf p hp hd x
      · simp [evenTag,hi0,hi1,Prod.snd_sum]
    · simpa [evenTag,hi0,hi1] using regPair_fibre B W p hp hd (eCode (i/2)) (eBucket (i/2)) x
theorem base_fibre (p : ℕ) (hp : Nat.Prime p) (hd : p∣m) (i : ℕ) (x : ZMod m) :
    ∑ l : Fin p,base B W i (x+(l:ℕ) • ((m/p:ℕ):ZMod m))=0 := by
  by_cases hie : i%2=0
  · apply Prod.ext
    · simpa [base,hie,Prod.fst_sum] using even_fibre B W p hp hd i x
    · simp [base,hie,Prod.snd_sum]
  · apply Prod.ext
    · simp [base,hie,Prod.fst_sum]
    · simpa [base,oddTag,hie,Prod.snd_sum] using regPair_fibre B W p hp hd (oCode (i/2)) (oBucket (i/2)) x
#print axioms base_eq
#print axioms base_neg_eq
#print axioms base_fibre
end CyclePilotHighClass
