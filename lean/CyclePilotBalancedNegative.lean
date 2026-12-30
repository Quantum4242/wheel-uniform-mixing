import CyclePilotBalancedArray
import CyclePilotCoreRowLaw

/-! Complete normalized negative balanced law for introduction of an
odd prime q>=11 not dividing the odd base. -/
noncomputable section
namespace CyclePilotBalancedNegative
open scoped BigOperators ComplexConjugate
open Finset AddChar CyclePilotPrimeIntroCRT CyclePilotBalancedArray CyclePilotBalancedArrayMask CyclePilotBalancedMoment CyclePilotBalancedMomentRows
open CyclePilotCoreRowLaw CyclePilotProductCharacters CyclePilotCharacterWindow
variable {m q : ℕ} [NeZero m] [Fact q.Prime] [NeZero (m*q)] {n : ℕ}

theorem atom_power_sum (f : ZMod m→ZMod q→ZMod q) (C : ZMod m→V q n)
    (hC : ∀ i j,C i+C j≠0) (i : ZMod m) (b : ZMod q) (k : ℤ) (hk : ¬(q:ℤ)∣k) :
    (∑ a : U q×V q n,((atom f C a i b)^k:Circle):ℂ)=0 := by
  classical
  have hi : C i≠0 := fun h=>hC i i (by simp [h])
  have hvec : k • C i≠0 := by
    intro h
    apply hi
    funext l
    have he := congrFun h l
    change k • C i l=0 at he
    have hk' : (k:ZMod q)≠0 := fun h=>hk ((CharP.intCast_eq_zero_iff (ZMod q) q k).mp h)
    rw [zsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hk'
  have he (a : U q×V q n) :
      (((atom f C a i b)^k:Circle):ℂ)=ch (cyclicChar q a.1.val) (k • f i b)*ch (piChar a.2) (k • C i) := by
    simp only [atom,mul_zpow,← map_zsmul_eq_zpow,Circle.coe_mul,ch]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum,vector_sum,if_neg hvec,mul_zero,sum_const_zero]

theorem diff_reindex (hc : m.Coprime q) (f : ZMod m→ZMod q→ZMod q) (C : ZMod m→V q n)
    (a : U q×V q n) (h : ZMod (m*q)) :
    (∑ j,(phase hc f C a (j+h):ℂ)*conj (phase hc f C a j:ℂ))=
      ∑ i:ZMod m,∑ b:ZMod q,(atom f C a (i+(crt hc h).1) (b+(crt hc h).2):ℂ)*conj (atom f C a i b:ℂ) := by
  classical
  unfold phase
  simp_rw [map_add,Prod.fst_add,Prod.snd_add]
  let g (p : ZMod m×ZMod q) : ℂ := (atom f C a (p.1+(crt hc h).1) (p.2+(crt hc h).2):ℂ)*conj (atom f C a p.1 p.2:ℂ)
  calc
    _ = ∑ p,g p := (crt hc).toEquiv.sum_comp g
    _ = _ := Fintype.sum_prod_type g

theorem sum_reindex (hc : m.Coprime q) (f : ZMod m→ZMod q→ZMod q) (C : ZMod m→V q n)
    (a : U q×V q n) (h : ZMod (m*q)) :
    (∑ j,(phase hc f C a (j+h):ℂ)*(phase hc f C a j:ℂ))=
      ∑ i:ZMod m,∑ b:ZMod q,(atom f C a (i+(crt hc h).1) (b+(crt hc h).2):ℂ)*(atom f C a i b:ℂ) := by
  classical
  unfold phase
  simp_rw [map_add,Prod.fst_add,Prod.snd_add]
  let g (p : ZMod m×ZMod q) : ℂ := (atom f C a (p.1+(crt hc h).1) (p.2+(crt hc h).2):ℂ)*(atom f C a p.1 p.2:ℂ)
  calc
    _ = ∑ p,g p := (crt hc).toEquiv.sum_comp g
    _ = _ := Fintype.sum_prod_type g

theorem normalized_reindex {I H J : Type*} [Fintype I] [Fintype H] [Fintype J]
    (F : J→I→H→ℂ) (w : ℝ) :
    (∑ a:J,(w:ℂ)*∑ i:I,∑ b:H,F a i b)=(w:ℂ)*∑ i:I,∑ b:H,∑ a:J,F a i b := by
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem balanced_negative (hm1 : 1<m) (hm : Odd m) (hq : 11≤q) (hc : m.Coprime q)
    (powers : Finset ℤ) (hpows : ∀ k∈powers,¬(q:ℤ)∣k) :
    ∃ n : ℕ, Nonempty (RowLaw (m*q) (U q×V q n)
      (fun h=>if (crt hc h).1=0 then -((q:ℝ)*((m:ℝ)-1)/((q:ℝ)-1)) else 0) powers) := by
  classical
  have hqodd := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have ho := hm.mul hqodd
  have hdiv := (Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm
  obtain ⟨f,hf,hfc,hfr,hinj,hzero⟩ := array_exists hm hq
  obtain ⟨n,C,hCc,hC,hCopp⟩ := CyclePilotFiniteScalarFilter.finite_vector_filter hm (by omega) hdiv
  have hCr (i : ZMod m) : C (-i)=C i := (hC _ _).2 (Or.inr rfl)
  let J := U q×V q n
  let w : ℝ := 1/(Fintype.card J:ℝ)
  have hcardU : Fintype.card (U q)=q-1 := by rw [Fintype.card_subtype_compl]; simp
  have hcard : (Fintype.card J:ℂ)=((q:ℂ)-1)*(Fintype.card (V q n):ℂ) := by
    dsimp [J]
    rw [Fintype.card_prod,hcardU]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q)]
    norm_num
  haveI : Nonempty J := ⟨(⟨1,one_ne_zero⟩,0)⟩
  have hpos : (0:ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hw : (w:ℂ)=1/(Fintype.card J:ℂ) := by simp [w]
  refine ⟨n,⟨⟨fun _=>w,phase hc f C,fun _=>by dsimp [w]; positivity,?_,
    phase_legal hm1 ho hc f C hf hfc hfr hCc hCr,phase_reflect hc f C hf hCr,?_,?_,?_⟩⟩⟩
  · change ∑ a : J,w=1
    rw [sum_const,card_univ,nsmul_eq_mul]
    dsimp [w]
    field_simp [hpos.ne']
  · intro h hh
    simp_rw [diff_reindex]
    rw [normalized_reindex]
    by_cases ha:(crt hc h).1=0
    · have hb : (crt hc h).2≠0 := by
        intro he
        apply hh
        apply (crt hc).injective
        rw [map_zero]
        exact Prod.ext ha he
      rw [if_pos ha]
      simp_rw [ha,add_zero]
      rw [diff_axis_raw f C hC (double_zmod hqodd) hinj hzero _ hb,hw,hcard]
      simp only [ZMod.card]
      push_cast
      have hv : (Fintype.card (V q n):ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
      have hqR : (1:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).one_lt
      have hq' : (q:ℂ)-1≠0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr hqR) : (q:ℝ)-1≠0)
      field_simp [hv,hq']
    · rw [if_neg ha,diff_nonzero_raw f C hC (double_zmod hm) (double_zmod hqodd) hf hinj _ ha,mul_zero,Complex.ofReal_zero]
  · intro h
    simp_rw [sum_reindex]
    rw [normalized_reindex,sum_row_raw f C hCopp,mul_zero]
  · intro k hk
    rw [show (∑ a : J, (w:ℂ)*((phase hc f C a ((m*q/3:ℕ):ZMod (m*q))^k:Circle):ℂ))=
      (w:ℂ)*∑ a:J,((phase hc f C a ((m*q/3:ℕ):ZMod (m*q))^k:Circle):ℂ) by rw [mul_sum]]
    unfold phase
    rw [atom_power_sum f C hCopp _ _ k (hpows k hk),mul_zero]

#print axioms atom_power_sum
#print axioms diff_reindex
#print axioms sum_reindex
#print axioms normalized_reindex
#print axioms balanced_negative
end CyclePilotBalancedNegative
