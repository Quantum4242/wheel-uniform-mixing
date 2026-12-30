import CyclePilotRatioSquarefree
import CyclePilotResidueLabel
import CyclePilotRadicalArithmetic

/-! Extend one squarefree ratio mask to arbitrary odd repeated-prime
orders by paired lower residue blocks. -/
noncomputable section
namespace CyclePilotRatioResidue
open Finset CyclePilotPrimeIntroCRT CyclePilotResidueBlock CyclePilotRatioSquarefree CyclePilotRadical
variable {F : Type*} [Field F]

theorem harmonic_affine_neg {N : ℕ} [NeZero N] (A : ZMod N→F) (hA : Harmonic A)
    (c : ZMod N) : Harmonic (fun a=> A (c-a)) := by
  intro p hp hd x
  let s := ((N/p:ℕ):ZMod N)
  let y := c-x-(p-1) • s
  have he (l : Fin p) : c-(x+(l:ℕ) • s)=y+(l.rev:ℕ) • s := by
    have hnum : (p-1 : ℕ)=(l:ℕ)+(l.rev:ℕ) := by rw [Fin.val_rev]; omega
    change c-(x+(l:ℕ) • s)=c-x-(p-1) • s+(l.rev:ℕ) • s
    rw [hnum,add_nsmul]
    abel
  calc
    _ = ∑ l : Fin p,A (y+(l.rev:ℕ) • s) := by
      apply sum_congr rfl
      intro l hl
      rw [← he]
    _ = ∑ l : Fin p,A (y+(l:ℕ) • s) := by
      simpa only [Fin.revPerm_apply] using Equiv.sum_comp (Fin.revPerm (n:=p)) (fun l : Fin p=>A (y+(l:ℕ) • s))
    _ = 0 := hA p hp hd y

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]

def blockRatio (b : ℕ) (r : F) (A : ZMod N→F) (t : Fin M) (a : ZMod N) : F :=
  if t.val≤b then A a else r*A (mirrorHigh t a)

def residueRatio (b : ℕ) (r : F) (A : ZMod N→F) (j : ZMod (M*N)) : F :=
  let z := (blockEquiv M N).symm j
  blockRatio b r A z.1 z.2

theorem residueRatio_block (b : ℕ) (r : F) (A : ZMod N→F) (t : Fin M) (a : ZMod N) :
    residueRatio b r A (blockEquiv M N (t,a))=blockRatio b r A t a := by
  simp [residueRatio]

theorem ratio_residue_lift (b : ℕ) (hM : M=2*b+1)
    (hc : ∀ p : ℕ,p.Prime → p∣M*N → p∣N)
    (r : F) (hr0 : r≠0) (A : ZMod N→F) (hA : Harmonic A) (hn : ∀ a,A a≠0)
    (hR : ∀ x,x≠0 → A (-x)=r*A x ∨ A (-x)=r⁻¹*A x) :
    ∃ C : ZMod (M*N)→F, Harmonic C ∧ (∀ x,C x≠0) ∧
      ∀ x,x≠0 → C (-x)=r*C x ∨ C (-x)=r⁻¹*C x := by
  classical
  let C : ZMod (M*N)→F := residueRatio (M:=M) b r A
  refine ⟨C,?_,?_,?_⟩
  · intro p hp hd j
    obtain ⟨⟨t,a⟩,rfl⟩ := (blockEquiv M N).surjective j
    simp_rw [C,blockEquiv_prime_shift t a p (hc p hp hd),residueRatio_block,blockRatio]
    by_cases h:t.val≤b
    · simp_rw [if_pos h]
      exact hA p hp (hc p hp hd) a
    · simp_rw [if_neg h,← mul_sum]
      have ht : t.val≠0 := by omega
      have he (x : ZMod N) : mirrorHigh t x=(-1:ZMod N)-x := by simp [mirrorHigh,ht]; abel
      simp_rw [he]
      rw [harmonic_affine_neg A hA (-1) p hp (hc p hp hd) a,mul_zero]
  · intro j
    obtain ⟨⟨t,a⟩,rfl⟩ := (blockEquiv M N).surjective j
    simp only [C]
    rw [residueRatio_block,blockRatio]
    split_ifs
    · exact hn _
    · exact mul_ne_zero hr0 (hn _)
  · intro j hj
    obtain ⟨⟨t,a⟩,rfl⟩ := (blockEquiv M N).surjective j
    simp only [C,← blockEquiv_mirror,residueRatio_block]
    by_cases ht:t.val=0
    · have ha : a≠0 := by
        intro h
        apply hj
        rw [h,blockEquiv_apply]
        simp [ht,embed_zero]
      have hm : (mirrorResidue t).val=0 := by simp [mirrorResidue,ht]
      simpa [blockRatio,hm,ht,mirrorHigh] using hR a ha
    · have hm := mirrorResidue_val_pos t ht
      by_cases h:t.val≤b
      · have h' : ¬ (mirrorResidue t).val≤b := by omega
        left
        rw [blockRatio,if_neg h',mirrorHigh_involutive,blockRatio,if_pos h]
      · have h' : (mirrorResidue t).val≤b := by omega
        right
        rw [blockRatio,if_pos h',blockRatio,if_neg h,← mul_assoc,inv_mul_cancel₀ hr0,one_mul]

theorem actual_ratio_mask {m : ℕ} [NeZero m] (hm : Odd m)
    (r : F) (hr0 : r≠0) (hr1 : r≠1) (hrn : r≠-1) :
    ∃ A : ZMod m→F, Harmonic A ∧ (∀ x,A x≠0) ∧
      ∀ x,x≠0 → A (-x)=r*A x ∨ A (-x)=r⁻¹*A x := by
  have he : excess m*radical m=m := excess_mul_radical m
  have hoe := excess_odd hm
  obtain ⟨b,hb⟩ := hoe
  letI : NeZero (excess m) := ⟨by omega⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [he]; exact NeZero.ne m⟩
  have hc (p : ℕ) (hp : p.Prime) (hd : p∣excess m*radical m) : p∣radical m := by
    rw [he] at hd
    exact radical_prime_cover (NeZero.ne m) hp hd
  obtain ⟨A,hA,hn,hR⟩ := squarefree_ratio_mask (radical_odd hm) (radical_squarefree m) r hr0 hr1 hrn
  have h := ratio_residue_lift b (by omega : excess m=2*b+1) hc r hr0 A hA hn hR
  rwa [he] at h

#print axioms harmonic_affine_neg
#print axioms ratio_residue_lift
#print axioms actual_ratio_mask
end CyclePilotRatioResidue
