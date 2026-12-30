import CyclePilotTernaryTop

/-! The small omitted set for the ternary two-prime reflection label.
No primality assumption on the odd target modulus. -/
noncomputable section
namespace CyclePilotTernaryGeneral
open Finset CyclePilotReflectionAxis
open scoped Classical
variable {M : ℕ} [NeZero M]

private theorem cast_ne_zero {n : ℕ} (hn : 0 < n) (hM : n < M) :
    (n : ZMod M) ≠ 0 := by
  intro h
  exact (Nat.not_le_of_lt hM) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n M).1 h))

private theorem cast_inj_lt {n k : ℕ} (hn : n < M) (hk : k < M)
    (he : (n : ZMod M) = (k : ZMod M)) : n = k := by
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hn,ZMod.val_natCast_of_lt hk] at h
  exact h

theorem omitted_general (h k : ℕ) (hh : 2 ≤ h) (hk : 1≤k) (hkh : k≤h) (hM : M=2*h+1) :
    ∃ C : Finset (ZMod M), C.card = k ∧
      (1 : ZMod M) ∈ C ∧ (-2 : ZMod M) ∉ C ∧ ∑ x ∈ C, x = 1 := by
  classical
  letI : Fact (1 < M) := ⟨by omega⟩
  let r := (k-1)/2
  let R : Finset (ZMod M) := (range r).image (fun i => ((i+3:ℕ):ZMod M))
  let N := R.image Neg.neg
  let B : Finset (ZMod M) := if k%2=0 then {0,1} else {1}
  have hlt (i : ℕ) (hi : i < r) : i+3 ≤ h := by dsimp [r] at hi; omega
  have hltM (i : ℕ) (hi : i < r) : i+3 < M := by have := hlt i hi; omega
  have hrep {x : ZMod M} (hx : x ∈ R) : ∃ i, i < r ∧ (↑(i+3) : ZMod M) = x := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,he⟩
  have hRc : R.card = r := by
    rw [show R = (range r).image (fun i => ((i+3:ℕ):ZMod M)) from rfl, card_image_of_injOn, card_range]
    intro i hi j hj he
    have h := cast_inj_lt (hltM i (mem_range.mp hi)) (hltM j (mem_range.mp hj)) he
    omega
  have hNc : N.card = r := by
    rw [show N = R.image Neg.neg from rfl, card_image_of_injective _ neg_injective,hRc]
  have hNs : ∑ x ∈ N, x = -(∑ x ∈ R,x) := by
    rw [show N=R.image Neg.neg from rfl,sum_image (fun a _ b _ h => neg_injective h),sum_neg_distrib]
  have hnR (x y : ZMod M) (hx : x ∈ R) (hy : y ∈ R) : x ≠ -y := by
    obtain ⟨i,hi,hix⟩ := hrep hx
    obtain ⟨j,hj,hjy⟩ := hrep hy
    have hi' := hlt i hi
    have hj' := hlt j hj
    intro he
    have hz : ((i+3+(j+3):ℕ):ZMod M) = 0 := by
      rw [Nat.cast_add,hix,hjy,he,neg_add_cancel]
    exact cast_ne_zero (by omega : 0 < i+3+(j+3)) (by omega : i+3+(j+3)<M) hz
  have hRN : Disjoint R N := by
    rw [disjoint_left]
    intro x hx hN
    obtain ⟨y,hy,he⟩ := mem_image.mp hN
    exact hnR x y hx hy he.symm
  have hR0 : (0:ZMod M) ∉ R := by
    intro hx
    obtain ⟨i,hi,he⟩ := hrep hx
    exact cast_ne_zero (by omega : 0 < i+3) (hltM i hi) he
  have hR1 : (1:ZMod M) ∉ R := by
    intro hx
    obtain ⟨i,hi,he⟩ := hrep hx
    have h := cast_inj_lt (hltM i hi) (by omega : 1 < M) (by simpa using he)
    omega
  have hR2 : (2:ZMod M) ∉ R := by
    intro hx
    obtain ⟨i,hi,he⟩ := hrep hx
    have h := cast_inj_lt (hltM i hi) (by omega : 2 < M) (by simpa using he)
    omega
  have hRneg (k : ℕ) (hk : k ≤ 2) : -(k:ZMod M) ∉ R := by
    intro hx
    obtain ⟨i,hi,he⟩ := hrep hx
    have hi' := hlt i hi
    have hz : ((i+3+k:ℕ):ZMod M)=0 := by
      rw [Nat.cast_add,he,neg_add_cancel]
    exact cast_ne_zero (by omega : 0 < i+3+k) (by omega : i+3+k<M) hz
  have hN0 : (0:ZMod M) ∉ N := by
    intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    exact hR0 ((neg_eq_zero.mp he) ▸ hy)
  have hN1 : (1:ZMod M) ∉ N := by
    intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    have hy' : y = -(1:ZMod M) := by simpa using congrArg Neg.neg he
    rw [hy'] at hy
    exact hRneg 1 (by decide) (by simpa using hy)
  have hNneg2 : (-2:ZMod M) ∉ N := by
    intro hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    exact hR2 (neg_injective he ▸ hy)
  have hBmem (x : ZMod M) (hx : x∈B) : x=0 ∨ x=1 := by
    dsimp [B] at hx
    split_ifs at hx <;> simp_all
  have hBR : Disjoint B R := by
    rw [disjoint_left]
    intro x hx hy
    rcases hBmem x hx with rfl|rfl
    · exact hR0 hy
    · exact hR1 hy
  have hBN : Disjoint B N := by
    rw [disjoint_left]
    intro x hx hy
    rcases hBmem x hx with rfl|rfl
    · exact hN0 hy
    · exact hN1 hy
  have hBneg2 : (-2:ZMod M) ∉ B := by
    intro hx
    rcases hBmem _ hx with he|he
    · exact cast_ne_zero (by decide : 0 < 2) (by omega : 2<M) (neg_eq_zero.mp he)
    · have hz : ((3:ℕ):ZMod M)=0 := by
        have hz' := congrArg (fun x : ZMod M => 2+x) he
        norm_num at hz' ⊢
        linear_combination -hz'
      exact cast_ne_zero (by decide : 0 < 3) (by omega : 3<M) hz
  have hBs : ∑ x ∈ B,x = (1:ZMod M) := by
    dsimp [B]
    split_ifs <;> simp [zero_ne_one]
  have hBc : B.card = if k%2=0 then 2 else 1 := by
    dsimp [B]
    split_ifs <;> simp [zero_ne_one]
  have hB1 : (1:ZMod M) ∈ B := by dsimp [B]; split_ifs <;> simp
  let C := B ∪ (R∪N)
  have hBRN : Disjoint B (R∪N) := disjoint_union_right.mpr ⟨hBR,hBN⟩
  refine ⟨C,?_,?_,?_,?_⟩
  · rw [show C=B∪(R∪N) from rfl,card_union_of_disjoint hBRN,card_union_of_disjoint hRN,hBc,hRc,hNc]
    dsimp [r]
    split_ifs <;> omega
  · exact mem_union_left _ hB1
  · have hrn : (-2:ZMod M) ∉ R := by simpa using hRneg 2 (by decide)
    simp [C,hBneg2,hrn,hNneg2]
  · rw [show C=B∪(R∪N) from rfl,sum_union hBRN,sum_union hRN,hBs,hNs,add_neg_cancel,add_zero]
theorem special_top_general {Q : Type*} [Field Q] [Fintype Q]
    (h k : ℕ) (hh : 2 ≤ h) (hk : 1≤k) (hkh : k≤h) (hM : M=2*h+1) (hqchar : ringChar Q ≠ 2)
    (hqcard : Fintype.card Q = 2*(M-k)-1) :
    ∃ g : Q → ZMod M, g 0 = -2 ∧ (∀ x, g x ≠ 1) ∧
      (∑ x, g x) = 0 ∧ (∀ x y, g x=g y ↔ x=y ∨ x= -y) := by
  classical
  obtain ⟨C,hCc,hC1,hC2,hCs⟩ := omitted_general h k hh hk hkh hM
  let S := Cᶜ
  have hSc : S.card = M-k := by
    rw [show S=Cᶜ from rfl,card_compl,ZMod.card,hCc]
  have hSneg : (-2:ZMod M) ∈ S := by simp [S,hC2]
  have hS1 : (1:ZMod M) ∉ S := by simp [S,hC1]
  have hSs : ∑ x∈S,x = (-1:ZMod M) := by
    have he := sum_compl_add_sum C id
    change (∑ x∈S,x) + (∑ x∈C,x) = (∑ x : ZMod M,x) at he
    rw [hCs,CyclePilotTernary.sum_mod_zero (h+1) (by omega) (by omega : M=2*(h+1)-1)] at he
    exact eq_neg_of_add_eq_zero_left he
  obtain ⟨H,hH⟩ := CyclePilotNonsquare.chooseHalf (K := Q) hqchar
  let f := equiv H hH
  have hc : Fintype.card (Option (Pos H)) = Fintype.card ↥S := by
    rw [Fintype.card_option,Fintype.card_coe,hSc]
    have hc' := card_axis H hH
    omega
  let e0 : Option (Pos H) ≃ ↥S := Fintype.equivOfCardEq hc
  let e := e0.trans (Equiv.swap (e0 none) ⟨(-2:ZMod M),hSneg⟩)
  let t := fun u : Option (Pos H) => (e u).val
  let g := fun x : Q => t (forget (f.symm x))
  have ht0 : t none = -2 := by simp [t,e,Equiv.swap_apply_left]
  have hz : f.symm 0 = none := by
    apply f.injective
    rw [f.apply_symm_apply]
    rfl
  have hmem (x : Q) : g x ∈ S := (e (forget (f.symm x))).property
  refine ⟨g,by simp [g,hz,forget,ht0],fun x hx => hS1 (hx ▸ hmem x),?_,?_⟩
  · have hts : ∑ u,t u = -1 := by
      calc
        _ = ∑ x : ↥S,x.val := Equiv.sum_comp e Subtype.val
        _ = ∑ x∈S,x := by exact Finset.sum_attach S id
        _ = -1 := hSs
    have hpair : ∑ i : Pos H,t (some i) = 1 := by
      rw [Fintype.sum_option,ht0] at hts
      linear_combination hts
    calc
      _ = ∑ u : Option (Bool × Pos H),t (forget u) := Equiv.sum_comp f.symm _
      _ = 0 := by
        rw [Fintype.sum_option,Fintype.sum_prod_type]
        simp [forget,ht0,hpair]
  · intro x y
    change (e (forget (f.symm x))).val = (e (forget (f.symm y))).val ↔ _
    rw [Subtype.val_inj,e.injective.eq_iff,forget_eq,← equiv_neg H hH y]
    exact or_congr f.symm.injective.eq_iff f.symm.injective.eq_iff

#print axioms omitted_general
#print axioms special_top_general
end CyclePilotTernaryGeneral
