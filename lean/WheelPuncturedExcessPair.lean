import CyclePilotExcessLegal
import CyclePilotExcessTranslatedPool
import WheelPuncturedLaw
import CyclePilotCoreRowLaw

/-! Combine a certified central margin law with a finite translated
noncentral pool. All legal phase atoms and pair moments are exact. -/
noncomputable section
namespace WheelPuncturedExcess
open scoped BigOperators ComplexConjugate
open Finset CyclePilotExcessGeometry CyclePilotResidueBlock CyclePilotExcessPool CyclePilotCoreFiniteRetarget
open CyclePilotPrimeIntroCRT CyclePilotPhaseCriterion CyclePilotCorrelation
variable {M N b : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {I J : Type} [Fintype I] [Fintype J] {δ γ : ℝ}
variable (L : WheelPuncturedLaw.Law N I δ) (P : Translated N (Fin b) J (γ:ℂ))
variable (hb : 0<b) (hM : M=2*b+1)

def digit (hb : 0<b) (r : Fin M) : Fin b :=
  if h : 0<r.val ∧ r.val≤b then ⟨r.val-1,by omega⟩ else ⟨0,hb⟩

omit [NeZero M] in
theorem digit_eq (r s : Fin M) (hr : 0<r.val ∧ r.val≤b) (hs : 0<s.val ∧ s.val≤b) :
    digit hb r=digit hb s ↔ r=s := by
  constructor
  · intro he
    have hh := congrArg Fin.val he
    simp [digit,hr,hs] at hh
    exact Fin.ext (by omega)
  · rintro rfl; rfl

def blockFamily (a : I×J) (r : Fin M) (i : ZMod N) : Additive Circle :=
  if r.val=0 then Additive.ofMul (L.phase a.1 i)
  else Additive.ofMul (P.phase a.2 (digit hb r) i)

def phase (a : I×J) (x : ZMod (M*N)) : Circle :=
  (foldBlock b (blockFamily L P hb a) x).toMul

def weight (a : I×J) : ℝ := L.weight a.1*P.weight a.2

def high {b : ℕ} (x : ZMod (M*N)) : ZMod N := (canonPair b x).2
def blockID (hb : 0<b) (x : ZMod (M*N)) : Fin b := digit hb (canonPair b x).1

theorem phase_cases (a : I×J) (x : ZMod (M*N)) :
    phase L P hb a x =
      if low x=0 then L.phase a.1 (high (b:=b) x)
      else P.phase a.2 (blockID hb x) (high (b:=b) x) := by
  unfold phase foldBlock blockFamily high blockID
  simp only [canonPair_zero_iff]
  split <;> rfl

theorem weight_nonneg (a : I×J) : 0≤weight L P a :=
  mul_nonneg (L.nonneg _) (P.nonneg _)
theorem weight_mass : ∑ a : I×J,weight L P a=1 := by
  rw [Fintype.sum_prod_type]
  simp [weight,← mul_sum,P.mass,L.mass]

omit [NeZero M] [NeZero (M*N)] in
theorem family_harmonic (hN : 1<N) (a : I×J) (r : Fin M) : RootHarmonic (blockFamily L P hb a r) := by
  by_cases hr:r.val=0
  · simpa [blockFamily,hr,RootHarmonic,Harmonic] using legal_harmonic hN (L.phase a.1) (L.legal a.1)
  · simpa [blockFamily,hr,RootHarmonic,Harmonic] using P.harmonic a.2 (digit hb r)

omit [NeZero M] [NeZero (M*N)] in
theorem family_reflect (a : I×J) (r : Fin M) (hr : r.val=0) (i : ZMod N) :
    blockFamily L P hb a r (-i)=blockFamily L P hb a r i := by
  simp [blockFamily,hr,L.reflect]

include hM in
theorem phase_legal (hN : 1<N) (hoN : Odd N)
    (hcover : ∀ p : ℕ,p.Prime→p∣M*N→p∣N) (a : I×J) :
    legal lam (phase (M:=M) L P hb a) :=
  foldBlock_legal b hM hN hoN hcover _ (family_reflect L P hb a) (family_harmonic L P hb hN a)

include hM in
theorem phase_reflect (a : I×J) (x : ZMod (M*N)) :
    phase L P hb a (-x)=phase L P hb a x := by
  unfold phase
  rw [foldBlock_reflect b hM _ (family_reflect L P hb a)]

theorem product_expect (f : I→ℂ) (g : J→ℂ) :
    ∑ a : I×J,(weight L P a:ℂ)*(f a.1*g a.2)=
      (∑ i,(L.weight i:ℂ)*f i)*(∑ j,(P.weight j:ℂ)*g j) := by
  rw [Fintype.sum_prod_type]
  simp_rw [weight,Complex.ofReal_mul]
  calc
    _ = ∑ i,∑ j,((L.weight i:ℂ)*f i)*((P.weight j:ℂ)*g j) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [←mul_sum]; rw [←sum_mul]

theorem central_expect (f : I→ℂ) :
    ∑ a : I×J,(weight L P a:ℂ)*f a.1=∑ i,(L.weight i:ℂ)*f i := by
  have h : ∑ j : J,(P.weight j:ℂ)=1 := by exact_mod_cast P.mass
  simpa only [mul_one,h] using product_expect L P f (fun _=>1)

theorem outer_expect (f : J→ℂ) :
    ∑ a : I×J,(weight L P a:ℂ)*f a.2=∑ j,(P.weight j:ℂ)*f j := by
  have h : ∑ i : I,(L.weight i:ℂ)=1 := by exact_mod_cast L.mass
  simpa only [mul_one,one_mul,h] using product_expect L P (fun _=>1) f

include hM in
theorem blockID_eq {x y : ZMod (M*N)} (hx : low x≠0) (hy : low y≠0) :
    blockID hb x=blockID hb y ↔ low x=low y ∨ low x= -low y := by
  have h1 : 0<(canonPair b x).1.val ∧ (canonPair b x).1.val≤b :=
    ⟨Nat.pos_of_ne_zero (fun he=>hx ((canonPair_zero_iff b x).mp he)),canonPair_bound b hM x⟩
  have h2 : 0<(canonPair b y).1.val ∧ (canonPair b y).1.val≤b :=
    ⟨Nat.pos_of_ne_zero (fun he=>hy ((canonPair_zero_iff b y).mp he)),canonPair_bound b hM y⟩
  rw [blockID,blockID,digit_eq hb _ _ h1 h2,canonPair_rep_eq b hM]

include hM in
theorem high_equal {x y : ZMod (M*N)} (hx : low x≠0) (hy : low y≠0)
    (he : blockID hb x=blockID hb y) :
    high (b:=b) x=high (b:=b) y ↔ x=y ∨ x= -y := by
  constructor
  · intro hh
    have h1 : 0<(canonPair b x).1.val ∧ (canonPair b x).1.val≤b :=
      ⟨Nat.pos_of_ne_zero (fun hz=>hx ((canonPair_zero_iff b x).mp hz)),canonPair_bound b hM x⟩
    have h2 : 0<(canonPair b y).1.val ∧ (canonPair b y).1.val≤b :=
      ⟨Nat.pos_of_ne_zero (fun hz=>hy ((canonPair_zero_iff b y).mp hz)),canonPair_bound b hM y⟩
    exact canonPair_eq_reflected b x y (Prod.ext ((digit_eq hb _ _ h1 h2).mp he) hh)
  · rintro (rfl|he)
    · rfl
    · rw [he,high,high,canonPair_reflect_noncentral b hM y hy]

include hM in
theorem pair_difference (x y : ZMod (M*N)) :
    ∑ a : I×J,(weight L P a:ℂ)*(phase L P hb a x:ℂ)*conj (phase L P hb a y:ℂ) =
      if low x=0 ∧ low y=0 then
        ∑ i,(L.weight i:ℂ)*(L.phase i (high (b:=b) x):ℂ)*conj (L.phase i (high (b:=b) y):ℂ)
      else if low x=0 ∨ low y=0 then 0
      else if blockID hb x=blockID hb y then (if x=y ∨ x= -y then 1 else 0)
      else (γ:ℂ)/(N:ℂ) := by
  let X := high (b:=b) x
  let Y := high (b:=b) y
  let u := blockID hb x
  let v := blockID hb y
  by_cases hx:low x=0 <;> by_cases hy:low y=0 <;>
    simp only [phase_cases,hx,hy,true_and,false_and,or_true,or_false,ite_true,ite_false]
  · simp_rw [mul_assoc]
    exact central_expect L P (fun i=>(L.phase i X:ℂ)*conj (L.phase i Y:ℂ))
  · have hzero : ∑ j,(P.weight j:ℂ)*conj (P.phase j v Y:ℂ)=0 := by
      simpa using congrArg (starRingEnd ℂ) (P.first v Y)
    simp_rw [mul_assoc]
    rw [product_expect L P (fun i=>(L.phase i X:ℂ)) (fun j=>conj (P.phase j v Y:ℂ)),hzero,mul_zero]
  · simp_rw [mul_assoc]
    rw [show (∑ a : I×J,(weight L P a:ℂ)*((P.phase a.2 u X:ℂ)*conj (L.phase a.1 Y:ℂ))) =
        _ from sum_congr rfl (fun a _=>congrArg (fun z:ℂ=>(weight L P a:ℂ)*z)
          (mul_comm (P.phase a.2 u X:ℂ) (conj (L.phase a.1 Y:ℂ))))]
    rw [product_expect L P (fun i=>conj (L.phase i Y:ℂ)) (fun j=>(P.phase j u X:ℂ)),P.first,mul_zero]
  · simp_rw [mul_assoc]
    rw [outer_expect L P (fun j=>(P.phase j u X:ℂ)*conj (P.phase j v Y:ℂ))]
    simp_rw [← mul_assoc,P.ordinary]
    dsimp [X,Y,u,v]
    by_cases he : blockID hb x=blockID hb y
    · simp only [he,ite_true,high_equal hb hM hx hy he]
    · simp only [he,ite_false]

theorem pair_anomalous (x y : ZMod (M*N)) :
    ∑ a : I×J,(weight L P a:ℂ)*(phase L P hb a x:ℂ)*(phase L P hb a y:ℂ) =
      if low x=0 ∧ low y=0 then
        ∑ i,(L.weight i:ℂ)*(L.phase i (high (b:=b) x):ℂ)*(L.phase i (high (b:=b) y):ℂ)
      else 0 := by
  let X := high (b:=b) x
  let Y := high (b:=b) y
  let u := blockID hb x
  let v := blockID hb y
  by_cases hx:low x=0 <;> by_cases hy:low y=0 <;>
    simp only [phase_cases,hx,hy,true_and,false_and,ite_true,ite_false]
  · simp_rw [mul_assoc]
    exact central_expect L P (fun i=>(L.phase i X:ℂ)*(L.phase i Y:ℂ))
  · have hzero : ∑ j,(P.weight j:ℂ)*(P.phase j v Y:ℂ)=0 := by
      exact P.first v Y
    simp_rw [mul_assoc]
    rw [product_expect L P (fun i=>(L.phase i X:ℂ)) (fun j=>(P.phase j v Y:ℂ)),hzero,mul_zero]
  · simp_rw [mul_assoc]
    rw [show (∑ a : I×J,(weight L P a:ℂ)*((P.phase a.2 u X:ℂ)*(L.phase a.1 Y:ℂ))) =
        _ from sum_congr rfl (fun a _=>congrArg (fun z:ℂ=>(weight L P a:ℂ)*z)
          (mul_comm (P.phase a.2 u X:ℂ) ((L.phase a.1 Y:ℂ))))]
    rw [product_expect L P (fun i=>(L.phase i Y:ℂ)) (fun j=>(P.phase j u X:ℂ)),P.first,mul_zero]
  · simp_rw [mul_assoc]
    rw [outer_expect L P (fun j=>(P.phase j u X:ℂ)*(P.phase j v Y:ℂ))]
    simp_rw [← mul_assoc,P.anomalous]

#print axioms phase_legal
#print axioms pair_difference
#print axioms pair_anomalous
end WheelPuncturedExcess

