import CyclePilotFourfoldPrimeLabels

/-! Actual prime-fibre zero sums and relation soundness of the concrete
fourfold prime labels, including the two possible zero eigenvalues. -/
noncomputable section
namespace CyclePilotFourfoldPrimeLabels
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine CyclePilotProjection
open CyclePilotCharacterWindow

variable {h : ℕ}
local notation "p" => (2*h+1)
local notation "K" => (topSize h)
local notation "N" => (4*p)

theorem unit_two : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).2 (show Odd p from ⟨h,by ring⟩).coprime_two_left

theorem sum_col_zero : ∑ c : ZMod p,c=0 := by
  classical
  have hh : ∑ c : ZMod p,c = ∑ c : ZMod p,-c :=
    Fintype.sum_equiv (Equiv.neg (ZMod p)) id (fun c => -c) (by intro x; simp)
  rw [sum_neg_distrib] at hh
  have he : (2:ZMod p)*(∑ c : ZMod p,c)=0 := by linear_combination hh
  obtain ⟨u,hu⟩ := unit_two (h:=h)
  rw [← hu] at he
  have hg := congrArg (fun z : ZMod p => (↑u⁻¹ : ZMod p)*z) he
  simpa [← mul_assoc] using hg

theorem sum_tag_row (hh : 0<h) (r : ZMod 4) :
    ∑ c : ZMod p,tag r c=0 := by
  rcases row_cases r with rfl|rfl|rfl|rfl <;> apply Prod.ext
  all_goals simp [tag,Prod.fst_sum,Prod.snd_sum,cosineLabel_sum h hh,sum_col_zero,sum_neg_distrib]
  change (∑ x : ZMod p, -(id x))=0
  rw [sum_neg_distrib]
  change -(∑ x : ZMod p,x)=0
  rw [sum_col_zero,neg_zero]

theorem fibre_prime (hp : Nat.Prime p) (h7 : 7≤p) (x : ZMod N) :
    ∑ l : Fin p,label (x+(l:ℕ) • (4:ZMod N))=0 := by
  classical
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hf : (4:ZMod p)≠0 := by
    intro hz
    have hD := (ZMod.natCast_eq_zero_iff 4 p).mp (by exact_mod_cast hz)
    have := Nat.le_of_dvd (by decide : 0<4) hD
    omega
  let f : ZMod p → ZMod p := fun z => col x+4*z
  have hinj : Function.Injective f := by
    intro a b he
    apply mul_left_cancel₀ hf
    exact add_left_cancel he
  let E : ZMod p ≃ ZMod p := Equiv.ofBijective f
      ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv.trans E
  have he (l : Fin p) : e l=col x+4*(l.val:ℕ) := by
    change f ((ZMod.finEquiv p) l)=_
    have hv : (ZMod.finEquiv p l : ZMod p)=(l.val:ℕ) := by
      rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv p) l)]
      rfl
    rw [hv]
  have ht (l : Fin p) : label (x+(l:ℕ) • (4:ZMod N)) = tag (row x) (e l) := by
    unfold label
    rw [row_add,col_add,he]
    have hcast : (l:ℕ) • (4:ZMod N)=((4*l.val:ℕ):ZMod N) := by
      push_cast
      rw [nsmul_eq_mul]
      ring
    rw [hcast,row_natCast,col_natCast]
    push_cast
    rw [show (4:ZMod 4)=0 by decide, zero_mul,add_zero]
  rw [Fintype.sum_equiv e _ (fun c => tag (row x) c) ht]
  exact sum_tag_row (by omega) _

theorem label_zero_iff (x : ZMod N) : label x=0 ↔ lam x=0 := by
  have hdiv : 2∣N := ⟨2*p,by ring⟩
  have hf := eigenvalue_fibre_sum 2 Nat.prime_two hdiv x
  have hh : N/2=2*p := by omega
  rw [hh] at hf
  have hf' : eigenvalue x+eigenvalue (x+((2*p:ℕ):ZMod N))=0 := by
    simpa [Fin.sum_univ_two] using hf
  have hl : lam x+lam (x+((2*p:ℕ):ZMod N))=0 := by
    simpa [lam,Complex.add_re] using congrArg Complex.re hf'
  have hEq : lam x=0 ↔ x+((2*p:ℕ):ZMod N)=-x := by
    constructor
    · intro hz
      have he : lam (x+((2*p:ℕ):ZMod N))=lam x := by linarith
      rcases (lam_eq_iff _ _).mp he with he|he
      · have hzero : ((2*p:ℕ):ZMod N)=0 := by linear_combination he
        have hno : ((2*p:ℕ):ZMod N)≠0 := by
          intro h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hv
          omega
        exact False.elim (hno hzero)
      · exact he
    · intro he
      rw [he,lam_neg] at hl
      linarith
  have hcoord : x+((2*p:ℕ):ZMod N)=-x ↔
      row x+2=-row x ∧ col x=-col x := by
    constructor
    · intro he
      refine ⟨?_,?_⟩
      · have hh := congrArg row he
        rwa [row_add,row_half,row_neg] at hh
      · have hh := congrArg col he
        rwa [col_add,col_half,add_zero,col_neg] at hh
    · rintro ⟨hr,hc⟩
      apply (crt h).injective
      apply Prod.ext
      · change row (x+((2*p:ℕ):ZMod N))=row (-x)
        rwa [row_add,row_half,row_neg]
      · change col (x+((2*p:ℕ):ZMod N))=col (-x)
        rwa [col_add,col_half,add_zero,col_neg]
  have hr : row x+2=-row x ↔ row x=1 ∨ row x=3 := by
    generalize row x=r
    rcases row_cases r with rfl|rfl|rfl|rfl <;> simp
  have hc : col x=-col x ↔ col x=0 := by
    constructor
    · intro he
      have hh : (2:ZMod p)*col x=0 := by linear_combination he
      obtain ⟨u,hu⟩ := unit_two (h:=h)
      rw [← hu] at hh
      have hg := congrArg (fun z : ZMod p => (↑u⁻¹ : ZMod p)*z) hh
      simpa [← mul_assoc] using hg
    · intro h
      simp [h]
  rw [hEq,hcoord,hr,hc]
  exact tag_zero _ _

theorem label_sound (hp : Nat.Prime p) (h7 : 7≤p) :
    sound (fun x : ZMod N => lam x) label := by
  intro w hw
  have hf : ∀ r : ℕ, Nat.Prime r → r∣N → ∀ x : ZMod N,
      ∑ l : Fin r,label (x+(l:ℕ) • ((N/r:ℕ):ZMod N))=0 := by
    intro r hr hd x
    rcases hr.dvd_mul.mp hd with he|he
    · have he2 : r=2 :=
        (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
          (hr.dvd_of_dvd_pow (by simpa using he : r∣2^2))
      subst r
      rw [show N/2=2*p by omega]
      simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_nsmul,add_zero,one_nsmul]
      rw [label_half,add_neg_cancel]
    · have hep : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp he
      subst r
      rw [show N/p=4 by exact Nat.mul_div_cancel 4 (by omega : 0<p)]
      exact fibre_prime hp h7 x
  have hc : ∑ j, (w j:ℂ)*eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    unfold freq at hw
    exact_mod_cast hw
  have hz (x : ZMod N) (he : eigenvalue x=0) : label x=0 := by
    apply (label_zero_iff x).mpr
    simp [lam,he]
  exact (real_relation_all_orders_iff (by omega) label).2 ⟨label_reflect,hf,hz⟩ w hc

#print axioms sum_col_zero
#print axioms sum_tag_row
#print axioms fibre_prime
#print axioms label_zero_iff
#print axioms label_sound
end CyclePilotFourfoldPrimeLabels
