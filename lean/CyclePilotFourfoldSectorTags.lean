import CyclePilotFourfoldPowerFibres
import CyclePilotFourfoldPrimeUAM

/-! General CRT row transport for arbitrary odd-part sector labels, reusing
the previously checked physical index and zero-eigenvalue bridge. -/
noncomputable section
namespace CyclePilotFourfoldSectorTags
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotFourfoldPrimeLabels CyclePilotCharacterWindow CyclePilotProjection

variable {t : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
local notation "m" => (2*t+1)
local notation "N" => (4*m)

def tag (F : ZMod m→G) (S : ZMod m→H) (r : ZMod 4) (c : ZMod m) : G×H :=
    if r=0 then (F c,0) else if r=2 then (-F c,0)
    else if r=1 then (0,S c) else (0,-S c)

def label (F : ZMod m→G) (S : ZMod m→H) (x : ZMod N) : G×H :=
    tag F S (row x) (col x)

theorem tag_reflect (F : ZMod m→G) (S : ZMod m→H)
    (hF : ∀ c,F (-c)=F c) (hS : ∀ c,S (-c)=-S c)
    (r : ZMod 4) (c : ZMod m) : tag F S (-r) (-c)=tag F S r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl <;> simp [tag,hF,hS]

theorem tag_half (F : ZMod m→G) (S : ZMod m→H)
    (r : ZMod 4) (c : ZMod m) : tag F S (r+2) c = -tag F S r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl <;> simp [tag]

theorem label_reflect (F : ZMod m→G) (S : ZMod m→H)
    (hF : ∀ c,F (-c)=F c) (hS : ∀ c,S (-c)=-S c) (x : ZMod N) :
    label F S (-x)=label F S x := by
  unfold label
  rw [row_neg,col_neg,tag_reflect F S hF hS]

theorem label_half (F : ZMod m→G) (S : ZMod m→H) (x : ZMod N) :
    label F S (x+((2*m:ℕ):ZMod N))=-label F S x := by
  unfold label
  rw [row_add,col_add,row_half,col_half,add_zero,tag_half]

theorem label_sector (F : ZMod m→G) (S : ZMod m→H) (x : ZMod N) :
    if x.val%2=0 then (label F S x).2=0 else (label F S x).1=0 := by
  by_cases he : x.val%2=0
  · rw [if_pos he]
    rcases (rows_even x).mp he with hr|hr <;> simp [label,tag,hr]
  · rw [if_neg he]
    have hn : ¬(row x=0 ∨ row x=2) := fun h => he ((rows_even x).mpr h)
    rcases row_cases (row x) with hr|hr|hr|hr <;> simp_all [label,tag]

theorem label_zero (F : ZMod m→G) (S : ZMod m→H)
    (hF : ∀ c,F c≠0) (hS : ∀ c,S c=0 ↔ c=0) (x : ZMod N) :
    label F S x=0 ↔ lam x=0 := by
  have hh : ((row x=1 ∨ row x=3) ∧ col x=0) ↔ lam x=0 := by
    exact (CyclePilotFourfoldPrimeLabels.tag_zero (row x) (col x)).symm.trans
      (CyclePilotFourfoldPrimeLabels.label_zero_iff x)
  rw [← hh]
  rcases row_cases (row x) with hr|hr|hr|hr <;> simp [label,tag,hr,Prod.ext_iff,hF,hS]

theorem label_same_parity (F : ZMod m→G) (S : ZMod m→H)
    (hF : ∀ c d : ZMod m, ∀ a b : ℤ, (a=1 ∨ a=-1) → (b=1 ∨ b=-1) →
      a • F c=b • F d → a=b ∧ (c=d ∨ c=-d))
    (hS : Function.Injective S) (hSn : ∀ c,S (-c)=-S c)
    (x y : ZMod N) (hp : x.val%2=y.val%2)
    (he : label F S x=label F S y) : lam x=lam y := by
  have ht : tag F S (row x) (col x)=tag F S (row y) (col y) := he
  have hEq (hr : row x=row y) (hc : col x=col y) : x=y :=
    (crt t).injective (Prod.ext hr hc)
  have hNeg (hr : row x= -row y) (hc : col x= -col y) : x=-y := by
    apply (crt t).injective
    exact Prod.ext (hr.trans (row_neg y).symm) (hc.trans (col_neg y).symm)
  apply (lam_eq_iff _ _).mpr
  by_cases hx : x.val%2=0
  · have hy : y.val%2=0 := hp.symm.trans hx
    rcases (rows_even x).mp hx with hrx|hrx <;> rcases (rows_even y).mp hy with hry|hry
    · obtain ⟨_,hc⟩ := hF (col x) (col y) 1 1 (Or.inl rfl) (Or.inl rfl)
        (by simpa [tag,hrx,hry] using congrArg Prod.fst ht)
      rcases hc with hc|hc
      · exact Or.inl (hEq (hrx.trans hry.symm) hc)
      · exact Or.inr (hNeg (by simp [hrx,hry]) hc)
    · have hh := (hF (col x) (col y) 1 (-1) (Or.inl rfl) (Or.inr rfl)
        (by simpa [tag,hrx,hry] using congrArg Prod.fst ht)).1
      omega
    · have hh := (hF (col x) (col y) (-1) 1 (Or.inr rfl) (Or.inl rfl)
        (by simpa [tag,hrx,hry] using congrArg Prod.fst ht)).1
      omega
    · obtain ⟨_,hc⟩ := hF (col x) (col y) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        (by simpa [tag,hrx,hry] using congrArg Prod.fst ht)
      rcases hc with hc|hc
      · exact Or.inl (hEq (hrx.trans hry.symm) hc)
      · exact Or.inr (hNeg (by simp [hrx,hry]) hc)
  · have hy : y.val%2≠0 := fun he => hx (hp.trans he)
    have hodd (z : ZMod N) (hz : z.val%2≠0) : row z=1 ∨ row z=3 := by
      have hn : ¬(row z=0 ∨ row z=2) := fun he => hz ((rows_even z).mpr he)
      rcases row_cases (row z) with hr|hr|hr|hr <;> simp_all
    rcases hodd x hx with hrx|hrx <;> rcases hodd y hy with hry|hry
    · exact Or.inl (hEq (hrx.trans hry.symm) (hS (by simpa [tag,hrx,hry] using congrArg Prod.snd ht)))
    · right
      apply hNeg (by simp [hrx,hry])
      apply hS
      rw [hSn]
      simpa [tag,hrx,hry] using congrArg Prod.snd ht
    · right
      apply hNeg (by simp [hrx,hry])
      apply hS
      rw [hSn]
      have hh : -S (col x)=S (col y) := by simpa [tag,hrx,hry] using congrArg Prod.snd ht
      simpa using congrArg Neg.neg hh
    · exact Or.inl (hEq (hrx.trans hry.symm) (hS (by simpa [tag,hrx,hry] using congrArg Prod.snd ht)))

/-- Full physical relation soundness reduces to the odd-prime col fibre
sums and the reflection symmetries. -/
theorem label_sound (F : ZMod m→G) (S : ZMod m→H)
    (hF : ∀ c,F (-c)=F c) (hS : ∀ c,S (-c)=-S c)
    (hF0 : ∀ c,F c≠0) (hS0 : ∀ c,S c=0 ↔ c=0)
    (hFf : ∀ p : ℕ, Nat.Prime p → p∣m → ∀ c : ZMod m,
      ∑ l : Fin p,F (c+((4*(m/p)*l.val:ℕ):ZMod m))=0)
    (hSf : ∀ p : ℕ, Nat.Prime p → p∣m → ∀ c : ZMod m,
      ∑ l : Fin p,S (c+((4*(m/p)*l.val:ℕ):ZMod m))=0) :
    sound (fun x : ZMod N => lam x) (label F S) := by
  intro w hw
  have hf : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ x : ZMod N,
      ∑ l : Fin p,label F S (x+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    intro p hp hd x
    rcases hp.dvd_mul.mp hd with h4|hm
    · have he : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by simpa using h4 : p∣2^2))
      subst p
      rw [show N/2=2*m by omega]
      simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_nsmul,add_zero,one_nsmul]
      rw [label_half,add_neg_cancel]
    · have hdiv : N/p=4*(m/p) := Nat.mul_div_assoc _ hm
      rw [hdiv]
      have ht (l : Fin p) :
          label F S (x+(l:ℕ) • ((4*(m/p):ℕ):ZMod N)) =
            tag F S (row x) (col x+((4*(m/p)*l.val:ℕ):ZMod m)) := by
        have he : (l:ℕ) • ((4*(m/p):ℕ):ZMod N)=((4*(m/p)*l.val:ℕ):ZMod N) := by
          push_cast
          rw [nsmul_eq_mul]
          ring
        unfold label
        rw [he,row_add,row_natCast,col_add,col_natCast]
        have hz : ((4*(m/p)*l.val:ℕ):ZMod 4)=0 := by
          push_cast
          change (4:ZMod 4)*_ *_=0
          rw [show (4:ZMod 4)=0 by decide,zero_mul,zero_mul]
        rw [hz,add_zero]
      simp_rw [ht]
      rcases row_cases (row x) with hr|hr|hr|hr <;> apply Prod.ext
      all_goals simp [hr,tag,Prod.fst_sum,Prod.snd_sum,hFf p hp hm,hSf p hp hm,sum_neg_distrib]
      all_goals first | simpa only [Nat.cast_mul,Nat.cast_ofNat] using hFf p hp hm (col x) | simpa only [Nat.cast_mul,Nat.cast_ofNat] using hSf p hp hm (col x)
  have hc : ∑ j, (w j:ℂ)*eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    unfold freq at hw
    exact_mod_cast hw
  have hz (x : ZMod N) (he : eigenvalue x=0) : label F S x=0 := by
    apply (label_zero F S hF0 hS0 x).mpr
    simp [lam,he]
  exact (real_relation_all_orders_iff (by omega) (label F S)).2
    ⟨label_reflect F S hF hS,hf,hz⟩ w hc

#print axioms label_sector
#print axioms label_zero
#print axioms label_same_parity
#print axioms label_sound
end CyclePilotFourfoldSectorTags
