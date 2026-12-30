import WheelPuncturedBaseRouting
import WheelPuncturedMediumPrime

noncomputable section
namespace WheelPuncturedAllRouting
open scoped BigOperators
open Finset CyclePilotRadical CyclePilotSmallExcessDouble
open WheelPuncturedBaseRouting WheelPuncturedLargePrime WheelPuncturedReduction CyclePilotCoreFiniteRetarget

def Ordinary9 : Prop := ∀ (a:ℕ) [NeZero a],Odd a→3≤a→HasMargin a (1/9) ∅
def Prefix5 : Prop := ∀ (b a:ℕ) [NeZero a] (T:Finset ℕ),Base b→
    (∀ q∈T,q=11∨q=13)→a=b*∏ q∈T,q→3≤a→HasMargin a (1/5) ∅
def BasePunctured : Prop := ∀ (b:ℕ) [NeZero b],Base b→3≤b→¬Nat.Prime (radical b)→HasPuncture b

theorem radical_prime (p:ℕ) (hp:p.Prime) : radical p=p := by
  simp [radical,hp.primeFactors]

theorem smallMixed (H:Ordinary9) (HS:Prefix5) (HB:BasePunctured)
    {m:ℕ} [NeZero m] (ho:Odd m) (hm:3≤m) (hmix:¬Nat.Prime (radical m))
    (hex:SmallExcess m) : HasPuncture m := by
  obtain ⟨b,S,hb,hp,hfac⟩:=factor_small ho hex
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,prod_empty,mul_one] at hfac
    subst m
    exact HB b hb hm hmix
  let p:=S.max' he
  have hpm:p∈S:=S.max'_mem he
  obtain ⟨hpp,hp11⟩:=hp p hpm
  let T:=S.erase p
  let a:=b*∏ q∈T,q
  have hmprod : m=a*p := by
    dsimp [a,T]
    rw [mul_assoc,mul_comm (∏ q∈S.erase p,q) p,mul_prod_erase _ (fun q:ℕ=>q) hpm]
    exact hfac
  have hap:0<a := Nat.mul_pos (base_pos b hb) (prod_pos (fun q hq=>(hp q (mem_erase.mp hq).2).1.pos))
  have hoa:Odd a := odd_of_dvd_odd ⟨p,hmprod⟩ ho
  have ha:3≤a := by
    by_contra! h
    obtain ⟨k,hk⟩:=hoa
    have he:a=1 := by omega
    have hm':m=p:=by simpa [he] using hmprod
    apply hmix; rw [hm',radical_prime p hpp]; exact hpp
  letI : NeZero a := ⟨hap.ne'⟩
  letI : NeZero (2*a) := ⟨Nat.mul_ne_zero (by decide) hap.ne'⟩
  letI : NeZero p := ⟨hpp.ne_zero⟩
  letI : NeZero (a*p) := ⟨Nat.mul_ne_zero hap.ne' hpp.ne_zero⟩
  letI : NeZero (2*(a*p)) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne (a*p))⟩
  have hc : a.Coprime p := by
    dsimp [a]
    apply (base_coprime b p hb hpp hp11).mul_left
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨hne,hmem⟩:=mem_erase.mp hq
    exact (Nat.coprime_primes (hp q hmem).1 hpp).mpr hne
  apply (HasPuncture_congr hmprod).mpr
  by_cases h19:19≤p
  · obtain ⟨k,⟨L⟩⟩:=H a hoa ha
    exact largePrimeLaw L ha hoa hpp h19 hc
  · have hT : ∀ q∈T,q=11∨q=13 := by
      intro q hq
      obtain ⟨hne,hmem⟩:=mem_erase.mp hq
      obtain ⟨hqp,hq11⟩:=hp q hmem
      have hlt : q<p := lt_of_le_of_ne (S.le_max' q hmem) hne
      have hp17:p≤17 := by
        by_contra! h
        have h':p=18 := by omega
        rw [h'] at hpp
        exact (by decide:¬Nat.Prime 18) hpp
      have hq17:q<17 := by omega
      interval_cases q <;> revert hqp <;> decide
    obtain ⟨k,⟨L⟩⟩:=HS b a T hb hT rfl ha
    exact mediumPrimeLaw L ha hoa hpp hp11 hc

theorem allMixed (H:Ordinary9) (HS:Prefix5) (HB:BasePunctured)
    {m:ℕ} [NeZero m] (ho:Odd m) (hm:3≤m) (hmix:¬Nat.Prime (radical m)) :
    HasPuncture m := by
  by_cases he:7≤excess m
  · apply of_radical ho (by omega) he
    have hr:=radical_odd ho
    have hr3:3≤radical m := by
      have h1:=radical_gt_one (show 1<m by omega)
      obtain ⟨k,hk⟩:=hr; omega
    exact smallMixed H HS HB hr hr3 (by rw [radical_idem]; exact hmix)
      (Or.inl (radical_excess_one m))
  · have hx:SmallExcess m := by
      obtain ⟨k,hk⟩:=excess_odd ho
      unfold SmallExcess
      omega
    exact smallMixed H HS HB ho hm hmix hx

#print axioms smallMixed
#print axioms allMixed
end WheelPuncturedAllRouting
