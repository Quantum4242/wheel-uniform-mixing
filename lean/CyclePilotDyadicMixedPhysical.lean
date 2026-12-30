import CyclePilotDyadicRows
import CyclePilotFourfoldMixedReadout
import CyclePilotCorrelatedMassMargin
import CyclePilotProductCharacters
import CyclePilotFourfoldPrimeUAM
/-! Transport arbitrary legal quarter-row data to the actual spectrum of
C_(8*2^a*m) for every odd m and the general finite correlated-law synthesis. -/
noncomputable section
namespace CyclePilotDyadicMixedPhysical
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotProjection CyclePilotFourfoldPowerTags CyclePilotCharacterWindow
open CyclePilotPrimePowerPhysical CyclePilotDyadicRows CyclePilotRadical
open CyclePilotCorrelatedCycle CyclePilotCorrelatedCategories
open CyclePilotFourfoldPrimeUAM CyclePilotProductCharacters AddChar
variable {a m : ℕ} [NeZero m] {G H : Type*} [AddCommGroup G] [AddCommGroup H]
local notation "t" => (2^a)
local notation "D" => (8*t)
local notation "N" => (D*m)
local notation "L" => (4*t*m)

structure Pack (a m : ℕ) (G H : Type*) [NeZero m] [AddCommGroup G] [AddCommGroup H]
    extends Data (2^a) (ZMod m) (G×H) where
  sector : ∀ i≤2*2^a,∀ c, if i%2=0 then (f i c).2=0 else (f i c).1=0
  fibre : ∀ i≤2*2^a,∀ p : ℕ,Nat.Prime p → p∣m → ∀ c,∑ l : Fin p,
      f i (c+(l:ℕ) • ((m/p:ℕ):ZMod m))=0
  fibre_reflected : ∀ i≤2*2^a,∀ p : ℕ,Nat.Prime p → p∣m → ∀ c,∑ l : Fin p,
      f i (-(c+(l:ℕ) • ((m/p:ℕ):ZMod m)))=0

variable (ho : Odd m) (B : Pack a m G H)
theorem t_pos : 0<(2:ℕ)^a := by positivity
theorem m_pos : 0<m := NeZero.pos m

theorem dyadic_coprime (ho : Odd m) : Nat.Coprime D m := by
  have hD : D=2^(a+3) := by rw [pow_add]; ring
  rw [hD]
  exact ho.coprime_two_left.pow_left _

def crt : ZMod N ≃+* ZMod D × ZMod m := ZMod.chineseRemainder (dyadic_coprime ho)
def row (x : ZMod N) : ZMod D := (crt ho x).1
def col (x : ZMod N) : ZMod m := (crt ho x).2

def label (x : ZMod N) : G×H := tag B.toData (row ho x).val (col ho x)

theorem row_natCast (j : ℕ) : row ho (j:ZMod N)=(j:ZMod D) := by
  unfold row; rw [map_natCast]; rfl
theorem col_natCast (j : ℕ) : col ho (j:ZMod N)=(j:ZMod m) := by
  unfold col; rw [map_natCast]; rfl
theorem row_add (x y : ZMod N) : row ho (x+y)=row ho x+row ho y := by
  unfold row; rw [map_add]; rfl
theorem col_add (x y : ZMod N) : col ho (x+y)=col ho x+col ho y := by
  unfold col; rw [map_add]; rfl
theorem row_neg (x : ZMod N) : row ho (-x)=-row ho x := by
  unfold row; rw [map_neg]; rfl
theorem col_neg (x : ZMod N) : col ho (-x)=-col ho x := by
  unfold col; rw [map_neg]; rfl

theorem row_half : row ho ((L:ℕ):ZMod N)=(4*t:ℕ) := by
  rw [row_natCast]
  obtain ⟨r,hr⟩ := ho
  rw [hr,show 4*t*(2*r+1)=D*r+4*t by ring,Nat.cast_add,Nat.cast_mul D,ZMod.natCast_self,zero_mul,zero_add]

theorem col_half : col ho ((L:ℕ):ZMod N)=0 := by
  rw [col_natCast,Nat.cast_mul,ZMod.natCast_self,mul_zero]

theorem label_reflect (x : ZMod N) : label ho B (-x)=label ho B x := by
  unfold label
  rw [row_neg,col_neg,val_neg_reflect]
  exact tag_reflect B.toData _ (ZMod.val_lt _) _

theorem label_half (x : ZMod N) : label ho B (x+((L:ℕ):ZMod N))=-label ho B x := by
  have ht : 0<t := t_pos
  unfold label
  rw [row_add,row_half,col_add,col_half,add_zero,ZMod.val_add,ZMod.val_natCast_of_lt (by omega : 4*t<D)]
  exact tag_half B.toData _ (ZMod.val_lt _) _

theorem rows_parity (x : ZMod N) : x.val%2=(row ho x).val%2 := by
  have hr : row ho x=(x.val:ZMod D) := by
    calc
      row ho x = row ho ((x.val:ℕ):ZMod N) := congrArg (row ho) (ZMod.natCast_zmod_val x).symm
      _ = _ := row_natCast ho _
  rw [hr,ZMod.val_natCast]
  have hh := Nat.mod_add_div x.val D
  have he : D%2=0 := by omega
  exact (Nat.mod_mod_of_dvd _ (by exact ⟨4*t,by ring⟩ : 2∣D)).symm

theorem label_sector (x : ZMod N) :
    if x.val%2=0 then (label ho B x).2=0 else (label ho B x).1=0 := by
  rw [rows_parity ho]
  unfold label
  let r := (row ho x).val
  have hr : r<D := ZMod.val_lt _
  rcases row_cases r hr with h1|h2|h3|h4
  · rw [tag1 B.toData r h1]
    exact B.sector _ (by omega) _
  · rw [tag2 B.toData r h2]
    have he : r%2=(4*t-r)%2 := by omega
    rw [he]
    have hh := B.sector (4*t-r) (by omega) (-col ho x)
    split_ifs at hh ⊢ with heven <;> simpa using hh
  · rw [tag3 B.toData r h3]
    have he : r%2=(r-4*t)%2 := by omega
    rw [he]
    have hh := B.sector (r-4*t) (by omega) (col ho x)
    split_ifs at hh ⊢ with heven <;> simpa using hh
  · rw [tag4 B.toData r h4]
    have he : r%2=(8*t-r)%2 := by omega
    rw [he]
    exact B.sector _ (by omega) _

theorem row_neg_quarter (r : ZMod D) :
    r+((4*t:ℕ):ZMod D)=-r ↔ r.val=2*t ∨ r.val=6*t := by
  have ht : 0<t := t_pos
  have hr := ZMod.val_lt r
  rw [← (ZMod.val_injective D).eq_iff,ZMod.val_add,ZMod.val_natCast_of_lt (by omega : 4*t<D),val_neg_reflect]
  unfold CyclePilotReduction.reflectExponent
  by_cases hz : r.val=0
  · rw [hz,if_pos rfl,zero_add,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [if_neg hz]
    by_cases hl : r.val<4*t
    · rw [Nat.mod_eq_of_lt (by omega : r.val+4*t<D)]
      omega
    · rw [show r.val+4*t=(r.val-4*t)+D by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : r.val-4*t<D)]
      omega

theorem label_zero_iff (x : ZMod N) : label ho B x=0 ↔ lam x=0 := by
  have ht : 0<t := t_pos
  have hm : 0<m := m_pos
  have hdiv : 2∣N := ⟨L,by ring⟩
  have hf := eigenvalue_fibre_sum 2 Nat.prime_two hdiv x
  have heN : N=2*L := by ring
  have hNdiv : N/2=L := by omega
  rw [hNdiv] at hf
  have hf' : eigenvalue x+eigenvalue (x+((L:ℕ):ZMod N))=0 := by
    simpa [Fin.sum_univ_two] using hf
  have hl : lam x+lam (x+((L:ℕ):ZMod N))=0 := by
    simpa [lam,Complex.add_re] using congrArg Complex.re hf'
  have hEq : lam x=0 ↔ x+((L:ℕ):ZMod N)=-x := by
    constructor
    · intro hz
      have he : lam (x+((L:ℕ):ZMod N))=lam x := by linarith
      rcases (lam_eq_iff _ _).mp he with he|he
      · have hzero : ((L:ℕ):ZMod N)=0 := by linear_combination he
        have hv := congrArg ZMod.val hzero
        have hlt : L<N := by nlinarith
        rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hv
        nlinarith
      · exact he
    · intro he; rw [he,lam_neg] at hl; linarith
  have hcoord : x+((L:ℕ):ZMod N)=-x ↔ row ho x+((4*t:ℕ):ZMod D)=-row ho x ∧ col ho x=-col ho x := by
    constructor
    · intro he
      refine ⟨?_,?_⟩
      · have hh := congrArg (row ho) he; rwa [row_add,row_half,row_neg] at hh
      · have hh := congrArg (col ho) he; rwa [col_add,col_half,add_zero,col_neg] at hh
    · rintro ⟨hr,hc⟩
      apply (crt ho).injective
      apply Prod.ext
      · change row ho (x+((L:ℕ):ZMod N))=row ho (-x)
        rwa [row_add,row_half,row_neg]
      · change col ho (x+((L:ℕ):ZMod N))=col ho (-x)
        rwa [col_add,col_half,add_zero,col_neg]
  have hc : col ho x=-col ho x ↔ col ho x=0 := by
    constructor
    · intro he
      have hu : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).2 ho.coprime_two_left
      obtain ⟨u,hu⟩ := hu
      have hh : (2:ZMod m)*col ho x=0 := by linear_combination he
      rw [← hu] at hh
      have hg := congrArg (fun z : ZMod m => (↑u⁻¹:ZMod m)*z) hh
      simpa [← mul_assoc] using hg
    · intro h; simp [h]
  rw [hEq,hcoord,row_neg_quarter,hc]
  exact tag_zero B.toData _ (ZMod.val_lt _) _

theorem label_same_parity (x y : ZMod N) (hp : x.val%2=y.val%2)
    (he : label ho B x=label ho B y) : lam x=lam y := by
  rw [rows_parity ho,rows_parity ho] at hp
  rcases tag_collision B.toData _ _ (ZMod.val_lt _) (ZMod.val_lt _) hp _ _ he with hh|hh
  · exact (lam_eq_iff _ _).mpr (Or.inl ((crt ho).injective (Prod.ext (ZMod.val_injective _ hh.1) hh.2)))
  · apply (lam_eq_iff _ _).mpr
    right
    apply (crt ho).injective
    have hr : row ho x= -row ho y := by
      rcases hh.1 with he|⟨hx,hy⟩
      · apply ZMod.val_injective _
        rw [val_neg_reflect]
        unfold CyclePilotReduction.reflectExponent
        have hno : (row ho y).val≠0 := by have := ZMod.val_lt (row ho x); omega
        rw [if_neg hno]
        omega
      · apply ZMod.val_injective _
        rw [val_neg_reflect,hy]
        simp [hx,CyclePilotReduction.reflectExponent]
    exact Prod.ext (hr.trans (row_neg ho y).symm) (hh.2.trans (col_neg ho y).symm)

theorem fibre_reindex_general {m p : ℕ} [NeZero m]
    (hp : Nat.Prime p) (hd : p∣m) (u : ℕ) (hf : (u:ZMod p)≠0)
    {B : Type*} [AddCommMonoid B] (F : ZMod m→B) (c : ZMod m) :
    ∑ l : Fin p,F (c+((u*(m/p)*l.val:ℕ):ZMod m)) =
      ∑ l : Fin p,F (c+(l:ℕ) • ((m/p:ℕ):ZMod m)) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let q := m/p
  have hm : q*p=m := Nat.div_mul_cancel hd
  let E : ZMod p ≃ ZMod p := Equiv.ofBijective (fun z => (u:ZMod p)*z)
    ⟨fun a b he => mul_left_cancel₀ hf he,
     Finite.injective_iff_surjective.mp (fun a b he => mul_left_cancel₀ hf he)⟩
  let e : Fin p ≃ Fin p := (CyclePilotAxis.finResidue p).trans (E.trans (CyclePilotAxis.finResidue p).symm)
  have he (l : Fin p) : (e l).val=(u*l.val)%p := by
    have heq : CyclePilotAxis.finResidue p (e l)=u*(CyclePilotAxis.finResidue p l) := by
      simp [e,E]
      rfl
    rw [CyclePilotAxis.finResidue_apply,CyclePilotAxis.finResidue_apply] at heq
    have hh := congrArg ZMod.val heq
    change (((e l).val:ℕ):ZMod p).val=(((u:ℕ):ZMod p)*(l.val:ZMod p)).val at hh
    rw [ZMod.val_natCast_of_lt (e l).isLt,← Nat.cast_mul,ZMod.val_natCast] at hh
    exact hh
  apply Fintype.sum_equiv e
  intro l
  apply congrArg (fun x : ZMod m=>F (c+x))
  rw [nsmul_eq_mul,he]
  change ((u*q*l.val:ℕ):ZMod m)=(((u*l.val)%p:ℕ):ZMod m)*(q:ZMod m)
  rw [← Nat.cast_mul]
  have hh := Nat.mod_add_div (u*l.val) p
  have hprod : u*q*l.val=((u*l.val)%p)*q+m*((u*l.val)/p) := by
    calc
      _ = q*(u*l.val) := by ring
      _ = q*((u*l.val)%p+p*((u*l.val)/p)) := congrArg (fun z => q*z) hh.symm
      _ = _ := by rw [← hm]; ring
  rw [hprod,Nat.cast_add,Nat.cast_mul m,ZMod.natCast_self,zero_mul,add_zero]

theorem dyadic_nonzero (ho : Odd m) {p : ℕ} (hp : Nat.Prime p) (hpm : p∣m) : ((D:ℕ):ZMod p)≠0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff D p).mp he
  have hD : D=2^(a+3) := by rw [pow_add]; ring
  rw [hD] at hd
  have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  have hodd := odd_of_dvd_odd hpm ho
  rw [h2] at hodd
  exact (by decide : ¬ Odd 2) hodd

theorem tag_fibre (ho : Odd m) {p : ℕ} (hp : Nat.Prime p) (hd : p∣m) (r : ℕ) (hr : r<D) (c : ZMod m) :
    ∑ l : Fin p,tag B.toData r (c+((D*(m/p)*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_reindex_general hp hd D (dyadic_nonzero (a:=a) ho hp hd)]
  rcases row_cases r hr with h1|h2|h3|h4
  · simp_rw [tag1 B.toData r h1]
    exact B.fibre _ (by omega) p hp hd _
  · simp_rw [tag2 B.toData r h2]
    rw [sum_neg_distrib,B.fibre_reflected _ (by omega) p hp hd _,neg_zero]
  · simp_rw [tag3 B.toData r h3]
    rw [sum_neg_distrib,B.fibre _ (by omega) p hp hd _,neg_zero]
  · simp_rw [tag4 B.toData r h4]
    exact B.fibre_reflected _ (by omega) p hp hd _

theorem label_sound :
    sound (fun x : ZMod N => lam x) (label ho B) := by
  intro w hw
  have hf : ∀ r : ℕ,Nat.Prime r → r∣N → ∀ x : ZMod N,
      ∑ l : Fin r,label ho B (x+(l:ℕ) • ((N/r:ℕ):ZMod N))=0 := by
    intro r hr hd x
    rcases hr.dvd_mul.mp hd with hD|hm
    · have hpow : D=2^(a+3) := by rw [pow_add]; ring
      rw [hpow] at hD
      have h2 : r=2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hD)
      subst r
      have heN : N=2*L := by ring
      rw [show N/2=L by omega]
      simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_nsmul,add_zero,one_nsmul]
      rw [label_half ho B,add_neg_cancel]
    · have hdiv : N/r=D*(m/r) := Nat.mul_div_assoc _ hm
      rw [hdiv]
      have ht (l : Fin r) :
          label ho B (x+(l:ℕ) • ((D*(m/r):ℕ):ZMod N))=
            tag B.toData (row ho x).val (col ho x+((D*(m/r)*l.val:ℕ):ZMod m)) := by
        have he : (l:ℕ) • ((D*(m/r):ℕ):ZMod N)=((D*(m/r)*l.val:ℕ):ZMod N) := by
          push_cast
          rw [nsmul_eq_mul]
          ring
        unfold label
        rw [he,row_add,row_natCast,col_add,col_natCast]
        rw [Nat.cast_mul (D*(m/r)),Nat.cast_mul D,ZMod.natCast_self,zero_mul,zero_mul,add_zero]
      simp_rw [ht]
      exact tag_fibre B ho hr hm _ (ZMod.val_lt _) _
  have hc : ∑ j, (w j:ℂ)*eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    unfold freq at hw
    exact_mod_cast hw
  have hz (x : ZMod N) (he : eigenvalue x=0) : label ho B x=0 := by
    apply (label_zero_iff ho B x).mpr
    simp [lam,he]
  have ht : 0<t := t_pos
  have hm : 0<m := m_pos
  have hn : 1<N := by nlinarith
  exact (real_relation_all_orders_iff hn (label ho B)).2
    ⟨label_reflect ho B,hf,hz⟩ w hc

#print axioms fibre_reindex_general
#print axioms label_reflect
#print axioms label_zero_iff
#print axioms label_same_parity
#print axioms label_sound
end CyclePilotDyadicMixedPhysical
