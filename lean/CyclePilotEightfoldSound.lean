import CyclePilotEightfoldLabels

/-! Actual physical prime-fibre soundness of the eightfold row map. -/
noncomputable section
namespace CyclePilotEightfoldLabels
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotCharacterWindow CyclePilotProjection
open CyclePilotFourfoldPowerTags CyclePilotFourfoldTopDigit CyclePilotEightfoldPacks

variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "N" => (8*m)
local notation "K" => (modulus h)
local notation "A" => (Fin k → ZMod p)

theorem fibre_multiplier_reindex (hp : Nat.Prime p) (u : ℕ) (hf : (u:ZMod p)≠0)
    {B : Type*} [AddCommMonoid B] (F : ZMod m→B) (c : ZMod m) :
    ∑ l : Fin p,F (c+((u*q*l.val:ℕ):ZMod m)) =
      ∑ l : Fin p,F (c+((q*l.val:ℕ):ZMod m)) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let E : ZMod p ≃ ZMod p := Equiv.ofBijective (fun z => (u:ZMod p)*z)
    ⟨fun a b he => mul_left_cancel₀ hf he,
     Finite.injective_iff_surjective.mp (fun a b he => mul_left_cancel₀ hf he)⟩
  let e : Fin p ≃ Fin p := (ZMod.finEquiv p).toEquiv.trans (E.trans (ZMod.finEquiv p).toEquiv.symm)
  have he (l : Fin p) : (e l).val=(u*l.val)%p := by
    have hv : (ZMod.finEquiv p l : ZMod p)=(l.val:ℕ) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p l)]
      rfl
    have hv' : (ZMod.finEquiv p (e l) : ZMod p)=((e l).val:ℕ) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv p (e l))]
      rfl
    have heq : (ZMod.finEquiv p (e l) : ZMod p)=(u:ZMod p)*(ZMod.finEquiv p l) := by
      simp [e,E]
      rfl
    rw [hv,hv'] at heq
    have hh := congrArg ZMod.val heq
    change (((e l).val:ℕ):ZMod p).val=(((u:ℕ):ZMod p)*(l.val:ZMod p)).val at hh
    rw [ZMod.val_natCast_of_lt (e l).isLt,← Nat.cast_mul,ZMod.val_natCast] at hh
    exact hh
  apply Fintype.sum_equiv e
  intro l
  congr 1
  rw [he]
  have hh := Nat.mod_add_div (u*l.val) p
  have hprod : u*q*l.val=q*((u*l.val)%p)+m*((u*l.val)/p) := by
    calc
      _ = q*(u*l.val) := by ring
      _ = q*((u*l.val)%p+p*((u*l.val)/p)) := congrArg (fun z => q*z) hh.symm
      _ = _ := by ring
  rw [hprod,Nat.cast_add,Nat.cast_mul (q*p),ZMod.natCast_self,zero_mul,add_zero]


theorem eight_nonzero (hp : Nat.Prime p) : (8:ZMod p)≠0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff 8 p).mp (by exact_mod_cast he)
  have hh : p∣2^3 := by simpa using hd
  have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hh)
  omega

theorem cosinePack_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,cosinePack (c+((8*q*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp)]
  exact cosinePack_fibre (by have := hp.two_le; omega) c

theorem sinePack_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,sinePack (c+((8*q*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp)]
  exact sinePack_fibre c

theorem oddPack_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,oddPack (c+((8*q*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp)]
  exact oddPack_fibre (by have := hp.two_le; omega) c

theorem oddPack_reflected_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,oddPack (-(c+((8*q*l.val:ℕ):ZMod m)))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp) (fun c => oddPack (-c))]
  exact oddPack_reflected_fibre (by have := hp.two_le; omega) c

theorem label_sound (hp : Nat.Prime p) :
    sound (fun x : ZMod N => lam x) label := by
  intro w hw
  have hf : ∀ r : ℕ,Nat.Prime r → r∣N → ∀ x : ZMod N,
      ∑ l : Fin r,label (x+(l:ℕ) • ((N/r:ℕ):ZMod N))=0 := by
    intro r hr hd x
    rcases hr.dvd_mul.mp hd with h8|hm
    · have h2 : r=2 :=
        (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
          (hr.dvd_of_dvd_pow (by simpa using h8 : r∣2^3))
      subst r
      rw [show N/2=4*m by omega]
      simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_nsmul,add_zero,one_nsmul]
      rw [label_half,add_neg_cancel]
    · have hprime : r=p := odd_prime_divisor hp r hr hm
      subst r
      have hdiv : N/p=8*q := by
        rw [Nat.mul_div_assoc _ (dvd_mul_left p q),Nat.mul_div_cancel q p_pos]
      rw [hdiv]
      have ht (l : Fin p) :
          label (x+(l:ℕ) • ((8*q:ℕ):ZMod N))=
            tag (row x) (col x+((8*q*l.val:ℕ):ZMod m)) := by
        have he : (l:ℕ) • ((8*q:ℕ):ZMod N)=((8*q*l.val:ℕ):ZMod N) := by
          push_cast
          rw [nsmul_eq_mul]
          ring
        unfold label
        rw [he,row_add,row_natCast,col_add,col_natCast]
        have hz : ((8*q*l.val:ℕ):ZMod 8)=0 := by
          push_cast
          change (8:ZMod 8)*_ *_=0
          rw [show (8:ZMod 8)=0 by decide,zero_mul,zero_mul]
        rw [hz,add_zero]
      simp_rw [ht]
      rcases row_cases (row x) with hr|hr|hr|hr|hr|hr|hr|hr <;> apply Prod.ext
      all_goals simp [hr,tag,Prod.fst_sum,Prod.snd_sum,cosinePack_fibre_eight hp,
        sinePack_fibre_eight hp,oddPack_fibre_eight hp,oddPack_reflected_fibre_eight hp,sum_neg_distrib]
      all_goals first | simpa [add_comm] using cosinePack_fibre_eight hp (col x) |
        simpa [add_comm] using sinePack_fibre_eight hp (col x) |
        simpa [add_comm] using oddPack_fibre_eight hp (col x) |
        simpa [add_comm] using oddPack_reflected_fibre_eight hp (col x)
  have hc : ∑ j, (w j:ℂ)*eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    unfold freq at hw
    exact_mod_cast hw
  have hz (x : ZMod N) (he : eigenvalue x=0) : label x=0 := by
    apply (label_zero_iff x).mpr
    simp [lam,he]
  have hmpos : 0<m := by positivity
  have hn : 1<N := by omega
  exact (real_relation_all_orders_iff hn label).2
    ⟨label_reflect,hf,hz⟩ w hc

#print axioms fibre_multiplier_reindex
#print axioms cosinePack_fibre_eight
#print axioms sinePack_fibre_eight
#print axioms oddPack_fibre_eight
#print axioms oddPack_reflected_fibre_eight
#print axioms label_sound
end CyclePilotEightfoldLabels
