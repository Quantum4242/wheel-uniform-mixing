import CyclePilotEightfoldSound
/-! Abstract eight-row packaging, independent of the choice of sector groups. -/
noncomputable section
namespace CyclePilotEightfoldGeneric
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotProjection CyclePilotFourfoldPowerTags CyclePilotEightfoldLabels
open CyclePilotCharacterWindow
variable {h k : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "N" => (8*m)
structure Pack (h k : ℕ) (G H : Type*) [AddCommGroup G] [AddCommGroup H] where
  cosinePack : ZMod ((2*h+1)^k*(2*h+1)) → G
  sinePack : ZMod ((2*h+1)^k*(2*h+1)) → G
  oddPack : ZMod ((2*h+1)^k*(2*h+1)) → H
  cosinePack_reflect : ∀ c, cosinePack (-c)=cosinePack c
  sinePack_reflect : ∀ c, sinePack (-c)=-sinePack c
  cosinePack_nonzero : ∀ c, cosinePack c≠0
  sinePack_zero_iff : ∀ c, sinePack c=0 ↔ c=0
  oddPack_nonzero : ∀ c, oddPack c≠0
  cosinePack_eq : ∀ c d, cosinePack c=cosinePack d ↔ c=d ∨ c=-d
  cosinePack_ne_neg : ∀ c d, cosinePack c≠ -cosinePack d
  sinePack_eq : ∀ c d, sinePack c=sinePack d ↔ c=d
  sinePack_eq_neg : ∀ c d, sinePack c=-sinePack d ↔ c=-d
  oddPack_eq : ∀ c d, oddPack c=oddPack d ↔ c=d
  oddPack_ne_neg : ∀ c d, oddPack c≠ -oddPack d
  cosine_sine_ne : ∀ c d, cosinePack c≠sinePack d
  cosine_sine_ne_neg : ∀ c d, cosinePack c≠ -sinePack d
  cosinePack_fibre : ∀ c, ∑ l : Fin (2*h+1), cosinePack (c+((((2*h+1)^k)*l.val:ℕ):ZMod ((2*h+1)^k*(2*h+1))))=0
  sinePack_fibre : ∀ c, ∑ l : Fin (2*h+1), sinePack (c+((((2*h+1)^k)*l.val:ℕ):ZMod ((2*h+1)^k*(2*h+1))))=0
  oddPack_fibre : ∀ c, ∑ l : Fin (2*h+1), oddPack (c+((((2*h+1)^k)*l.val:ℕ):ZMod ((2*h+1)^k*(2*h+1))))=0
  oddPack_reflected_fibre : ∀ c, ∑ l : Fin (2*h+1), oddPack (-(c+((((2*h+1)^k)*l.val:ℕ):ZMod ((2*h+1)^k*(2*h+1)))))=0
variable (D : Pack h k G H)
def tag (D : Pack h k G H) (r : ZMod 8) (c : ZMod m) : G×H :=
  if r=0 then (D.cosinePack c,0)
  else if r=1 then (0,D.oddPack c)
  else if r=2 then (D.sinePack c,0)
  else if r=3 then (0,-D.oddPack (-c))
  else if r=4 then (-D.cosinePack c,0)
  else if r=5 then (0,-D.oddPack c)
  else if r=6 then (-D.sinePack c,0)
  else (0,D.oddPack (-c))

def label (D : Pack h k G H) (x : ZMod N) : G×H := tag D (row x) (col x)

theorem tag_reflect (r : ZMod 8) (c : ZMod m) : tag D (-r) (-c)=tag D r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag,D.cosinePack_reflect,D.sinePack_reflect]

theorem tag_half (r : ZMod 8) (c : ZMod m) : tag D (r+4) c=-tag D r c := by
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [tag]

theorem label_reflect (x : ZMod N) : label D (-x)=label D x := by
  unfold label; rw [row_neg,col_neg,tag_reflect D]
theorem label_half (x : ZMod N) : label D (x+((4*m:ℕ):ZMod N))=-label D x := by
  unfold label; rw [row_add,col_add,row_half,col_half,add_zero,tag_half D]

theorem rows_parity (x : ZMod N) : x.val%2=(row x).val%2 := by
  have hr : row x=(x.val:ZMod 8) := by
    calc
      row x = row ((x.val:ℕ):ZMod N) := congrArg row (ZMod.natCast_zmod_val x).symm
      _ = _ := row_natCast _
  rw [hr,ZMod.val_natCast]
  have hh := Nat.mod_add_div x.val 8
  omega

theorem label_sector (x : ZMod N) :
    if x.val%2=0 then (label D x).2=0 else (label D x).1=0 := by
  rw [rows_parity]
  rcases row_cases (row x) with hr|hr|hr|hr|hr|hr|hr|hr <;> simp [label,tag,hr]

theorem tag_zero (r : ZMod 8) (c : ZMod m) :
    tag D r c=0 ↔ (r=2 ∨ r=6) ∧ c=0 := by
  rw [Prod.ext_iff]
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tag,D.cosinePack_nonzero,D.sinePack_zero_iff,D.oddPack_nonzero]

theorem label_zero_iff (x : ZMod N) : label D x=0 ↔ lam x=0 := by
  have hdiv : 2∣N := ⟨4*m,by ring⟩
  have hf := eigenvalue_fibre_sum 2 Nat.prime_two hdiv x
  rw [show N/2=4*m by omega] at hf
  have hf' : eigenvalue x+eigenvalue (x+((4*m:ℕ):ZMod N))=0 := by
    simpa [Fin.sum_univ_two] using hf
  have hl : lam x+lam (x+((4*m:ℕ):ZMod N))=0 := by
    simpa [lam,Complex.add_re] using congrArg Complex.re hf'
  have hEq : lam x=0 ↔ x+((4*m:ℕ):ZMod N)=-x := by
    constructor
    · intro hz
      have he : lam (x+((4*m:ℕ):ZMod N))=lam x := by linarith
      rcases (lam_eq_iff _ _).mp he with he|he
      · have hzero : ((4*m:ℕ):ZMod N)=0 := by linear_combination he
        have hv := congrArg ZMod.val hzero
        have hm : 0<m := by positivity
        have hlt : 4*m<8*m := by omega
        rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hv
        omega
      · exact he
    · intro he; rw [he,lam_neg] at hl; linarith
  have hcoord : x+((4*m:ℕ):ZMod N)=-x ↔ row x+4=-row x ∧ col x=-col x := by
    constructor
    · intro he
      refine ⟨?_,?_⟩
      · have hh := congrArg row he; rwa [row_add,row_half,row_neg] at hh
      · have hh := congrArg col he; rwa [col_add,col_half,add_zero,col_neg] at hh
    · rintro ⟨hr,hc⟩
      apply (crt h k).injective
      apply Prod.ext
      · change row (x+((4*m:ℕ):ZMod N))=row (-x)
        rwa [row_add,row_half,row_neg]
      · change col (x+((4*m:ℕ):ZMod N))=col (-x)
        rwa [col_add,col_half,add_zero,col_neg]
  have hr : row x+4=-row x ↔ row x=2 ∨ row x=6 := by
    rcases row_cases (row x) with hr|hr|hr|hr|hr|hr|hr|hr <;> simp [hr]
  have hc : col x=-col x ↔ col x=0 := by
    constructor
    · intro he
      have hu : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).2 (m_odd (h:=h) (k:=k)).coprime_two_left
      obtain ⟨u,hu⟩ := hu
      have hh : (2:ZMod m)*col x=0 := by linear_combination he
      rw [← hu] at hh
      have hg := congrArg (fun z : ZMod m => (↑u⁻¹:ZMod m)*z) hh
      simpa [← mul_assoc] using hg
    · intro h; simp [h]
  rw [hEq,hcoord,hr,hc]
  exact tag_zero D _ _

theorem tag_collision (r s : ZMod 8) (c d : ZMod m)
    (hp : r.val%2=s.val%2) (he : tag D r c=tag D s d) :
    (r=s ∧ c=d) ∨ (r=-s ∧ c=-d) := by
  have hC (a b : ZMod m) : -D.cosinePack a≠D.cosinePack b := Ne.symm (D.cosinePack_ne_neg b a)
  have hO (a b : ZMod m) : -D.oddPack a≠D.oddPack b := Ne.symm (D.oddPack_ne_neg b a)
  have hCS (a b : ZMod m) : -D.cosinePack a≠D.sinePack b := by
    intro h; exact D.cosine_sine_ne_neg a b (by simpa using congrArg Neg.neg h)
  have hSC (a b : ZMod m) : D.sinePack a≠D.cosinePack b := Ne.symm (D.cosine_sine_ne b a)
  have hSC' (a b : ZMod m) : -D.sinePack a≠D.cosinePack b := Ne.symm (D.cosine_sine_ne_neg b a)
  have hSC'' (a b : ZMod m) : D.sinePack a≠ -D.cosinePack b := Ne.symm (hCS b a)
  have heG := congrArg Prod.fst he
  have heH := congrArg Prod.snd he
  rcases row_cases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases row_cases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hp
  all_goals simp [tag,D.cosinePack_eq,D.cosinePack_ne_neg,hC,
    D.sinePack_eq,D.sinePack_eq_neg,D.oddPack_eq,D.oddPack_ne_neg,hO,
    D.cosine_sine_ne,D.cosine_sine_ne_neg,hCS,hSC,hSC',hSC''] at heG heH ⊢
  all_goals first | exact heG | exact heH | exact heG.symm | exact heH.symm | (simpa using congrArg Neg.neg heG) | (simpa using congrArg Neg.neg heH) | tauto | exact (D.sinePack_eq_neg c d).mp (by simpa using congrArg Neg.neg heG)

theorem label_same_parity (x y : ZMod N) (hp : x.val%2=y.val%2)
    (he : label D x=label D y) : lam x=lam y := by
  rw [rows_parity,rows_parity] at hp
  have ht : tag D (row x) (col x)=tag D (row y) (col y) := he
  rcases tag_collision D _ _ _ _ hp ht with hh|hh
  · exact (lam_eq_iff _ _).mpr (Or.inl ((crt h k).injective (Prod.ext hh.1 hh.2)))
  · apply (lam_eq_iff _ _).mpr
    right
    apply (crt h k).injective
    exact Prod.ext (hh.1.trans (row_neg y).symm) (hh.2.trans (col_neg y).symm)

theorem cosinePack_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,D.cosinePack (c+((8*q*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp)]
  exact D.cosinePack_fibre c

theorem sinePack_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,D.sinePack (c+((8*q*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp)]
  exact D.sinePack_fibre c

theorem oddPack_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,D.oddPack (c+((8*q*l.val:ℕ):ZMod m))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp)]
  exact D.oddPack_fibre c

theorem oddPack_reflected_fibre_eight (hp : Nat.Prime p) (c : ZMod m) :
    ∑ l : Fin p,D.oddPack (-(c+((8*q*l.val:ℕ):ZMod m)))=0 := by
  rw [fibre_multiplier_reindex hp 8 (eight_nonzero hp) (fun c => D.oddPack (-c))]
  exact D.oddPack_reflected_fibre c
theorem label_sound (hp : Nat.Prime p) :
    sound (fun x : ZMod N => lam x) (label D) := by
  intro w hw
  have hf : ∀ r : ℕ,Nat.Prime r → r∣N → ∀ x : ZMod N,
      ∑ l : Fin r,label D (x+(l:ℕ) • ((N/r:ℕ):ZMod N))=0 := by
    intro r hr hd x
    rcases hr.dvd_mul.mp hd with h8|hm
    · have h2 : r=2 :=
        (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
          (hr.dvd_of_dvd_pow (by simpa using h8 : r∣2^3))
      subst r
      rw [show N/2=4*m by omega]
      simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_nsmul,add_zero,one_nsmul]
      rw [label_half D,add_neg_cancel]
    · have hprime : r=p := odd_prime_divisor hp r hr hm
      subst r
      have hdiv : N/p=8*q := by
        rw [Nat.mul_div_assoc _ (dvd_mul_left p q),Nat.mul_div_cancel q p_pos]
      rw [hdiv]
      have ht (l : Fin p) :
          label D (x+(l:ℕ) • ((8*q:ℕ):ZMod N))=
            tag D (row x) (col x+((8*q*l.val:ℕ):ZMod m)) := by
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
      all_goals simp [hr,tag,Prod.fst_sum,Prod.snd_sum,cosinePack_fibre_eight D hp,
        sinePack_fibre_eight D hp,oddPack_fibre_eight D hp,oddPack_reflected_fibre_eight D hp,sum_neg_distrib]
      all_goals first | simpa [add_comm] using cosinePack_fibre_eight D hp (col x) |
        simpa [add_comm] using sinePack_fibre_eight D hp (col x) |
        simpa [add_comm] using oddPack_fibre_eight D hp (col x) |
        simpa [add_comm] using oddPack_reflected_fibre_eight D hp (col x)
  have hc : ∑ j, (w j:ℂ)*eigenvalue j=0 := by
    simp_rw [eigenvalue_real]
    unfold freq at hw
    exact_mod_cast hw
  have hz (x : ZMod N) (he : eigenvalue x=0) : label D x=0 := by
    apply (label_zero_iff D x).mpr
    simp [lam,he]
  have hmpos : 0<m := by positivity
  have hn : 1<N := by omega
  exact (real_relation_all_orders_iff hn (label D)).2
    ⟨label_reflect D,hf,hz⟩ w hc

#print axioms label_sound
#print axioms label_same_parity
#print axioms label_zero_iff
end CyclePilotEightfoldGeneric
