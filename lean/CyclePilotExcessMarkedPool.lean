import CyclePilotExcessRootHaar
import CyclePilotProductCharacters
import CyclePilotEvenRootMask

/-! Shared Haar and one global nontrivial character replace the
without-replacement finite-pool sampling. -/
noncomputable section
namespace CyclePilotExcessPool
open scoped BigOperators ComplexConjugate
open Finset CyclePilotProductCharacters CyclePilotCharacterWindow AddChar
open CyclePilotPrimeIntroCRT CyclePilotEvenRoot
variable {N R : ℕ} [NeZero N] [NeZero R]
variable {B J : Type*} [Fintype B] [Fintype J]

structure Pool (N : ℕ) [NeZero N] (B J : Type*) [DecidableEq B] [Fintype J] (γ : ℂ) where
  weight : J→ℝ
  phase : J→B→ZMod N→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=1
  harmonic : ∀ a b,Harmonic (fun i=>Additive.ofMul (phase a b i))
  first : ∀ b i,∑ a,(weight a:ℂ)*(phase a b i:ℂ)=0
  ordinary : ∀ b c i j,∑ a,(weight a:ℂ)*(phase a b i:ℂ)*conj (phase a c j:ℂ)=
    if i=j then (if b=c then 1 else γ) else 0
  anomalous : ∀ b c i j,∑ a,(weight a:ℂ)*(phase a b i:ℂ)*(phase a c j:ℂ)=0

def twistHom (k v : ZMod R) : ZMod R→+ Additive Circle where
  toFun x:=Additive.ofMul (cyclicChar R k (v*x))
  map_zero' := by simp
  map_add' x y := by change cyclicChar R k (v*(x+y))=cyclicChar R k (v*x)*cyclicChar R k (v*y); rw [mul_add,map_add_eq_mul]

theorem finite_factor {I K : Type*} [Fintype I] [Fintype K] (q : I→ℝ)
    (f : I→ℂ) (g : K→ℂ) (den : ℝ) :
    ∑ x : I×K,(q x.1/den:ℝ)*(f x.1*g x.2)=
      (∑ i,(q i:ℂ)*f i)*((∑ k,g k)/(den:ℂ)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Complex.ofReal_div,div_eq_mul_inv]
  calc
    _ = ∑ i,∑ k,((q i:ℂ)*f i)*((den:ℂ)⁻¹*g k) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ i,((q i:ℂ)*f i)*((den:ℂ)⁻¹*(∑ k,g k)) := by simp_rw [←mul_sum]
    _ = _ := by rw [←sum_mul]; ring

/-- Pair moments before the independent translation of block indices. -/
def markedPool [DecidableEq B] (H : RootHaar N J) (hR : 1<R)
    (tag : B→ZMod R) (hti : Function.Injective tag)
    (A : ZMod N→ZMod R) (hA : Harmonic A) (hu : ∀ i,IsUnit (A i)) :
    Pool N B (J×{k : ZMod R // k≠0}) (-1/((R:ℂ)-1)) := by
  classical
  let K := {k : ZMod R // k≠0}
  have hK : Fintype.card K+1=R := by
    change Fintype.card {a:ZMod R // ¬ a=0}+1=R
    rw [Fintype.card_subtype_compl (fun a:ZMod R=>a=0),Fintype.card_subtype_eq,ZMod.card]
    omega
  have hKR : (Fintype.card K:ℝ)=(R:ℝ)-1 := by
    have h : (Fintype.card K:ℝ)+1=R := by exact_mod_cast hK
    linarith
  have hKC : (Fintype.card K:ℂ)=(R:ℂ)-1 := by exact_mod_cast hKR
  have hK0 : (Fintype.card K:ℝ)≠0 := by
    have hr : (1:ℝ)<R := by exact_mod_cast hR
    rw [hKR]; linarith
  let W (x : J×K) := H.weight x.1/(Fintype.card K:ℝ)
  let C (k : K) (b : B) (i : ZMod N) : Circle := cyclicChar R k.val (tag b*A i)
  let Z (x : J×K) (b : B) (i : ZMod N) : Circle := H.phase x.1 i*C x.2 b i
  have cardC : (Fintype.card K:ℂ)≠0 := by exact_mod_cast hK0
  have norm (k : K) (b : B) (i : ZMod N) :
      (C k b i:ℂ)*conj (C k b i:ℂ)=1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  have dif (k : K) (b c : B) (i : ZMod N) :
      (C k b i:ℂ)*conj (C k c i:ℂ) =
        ch (cyclicChar R k.val) ((tag b-tag c)*A i) := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
    unfold C ch
    rw [← div_eq_mul_inv,←map_sub_eq_div,sub_mul]
  refine {
    weight:=W,phase:=Z,
    nonneg:=fun x=>div_nonneg (H.nonneg _) (by positivity),
    mass:=?_,harmonic:=?_,first:=?_,ordinary:=?_,anomalous:=?_
  }
  · rw [Fintype.sum_prod_type]
    change ∑ a : J,∑ k : K,H.weight a/(Fintype.card K:ℝ)=1
    simp only [sum_const,card_univ,nsmul_eq_mul]
    calc
      _ = ∑ a : J,H.weight a := by
        apply sum_congr rfl
        intro a _
        field_simp [hK0]
      _ = 1 := H.mass
  · intro x b p hp hd i
    change ∑ l : Fin p,Additive.ofMul (H.phase x.1 (i+(l:ℕ) • ((N/p:ℕ):ZMod N)) *
       C x.2 b (i+(l:ℕ) • ((N/p:ℕ):ZMod N)))=0
    change ∑ l : Fin p,(Additive.ofMul (H.phase x.1 (i+(l:ℕ) • ((N/p:ℕ):ZMod N))) +
       twistHom x.2.val (tag b) (A (i+(l:ℕ) • ((N/p:ℕ):ZMod N))))=0
    rw [sum_add_distrib,H.harmonic _ p hp hd i,← map_sum,hA p hp hd i,map_zero,add_zero]
  · intro b i
    change ∑ x : J×K,(H.weight x.1/(Fintype.card K:ℝ):ℝ)*
        ((H.phase x.1 i:ℂ)*(C x.2 b i:ℂ))=0
    rw [finite_factor H.weight (fun a=>(H.phase a i:ℂ)) (fun k : K=>(C k b i:ℂ)),H.first,zero_mul]
  · intro b c i j
    have he (x : J×K) :
        (W x:ℂ)*(Z x b i:ℂ)*conj (Z x c j:ℂ)=
        (H.weight x.1/(Fintype.card K:ℝ):ℝ)*
        (((H.phase x.1 i:ℂ)*conj (H.phase x.1 j:ℂ))*
         ((C x.2 b i:ℂ)*conj (C x.2 c j:ℂ))) := by
      simp [W,Z,map_mul]; ring
    rw [show (∑ x : J×K,(W x:ℂ)*(Z x b i:ℂ)*conj (Z x c j:ℂ)) = _ from sum_congr rfl fun x _=>he x]
    rw [finite_factor H.weight (fun a=>(H.phase a i:ℂ)*conj (H.phase a j:ℂ))
        (fun k : K=>(C k b i:ℂ)*conj (C k c j:ℂ))]
    simp only [←mul_assoc,H.ordinary]
    by_cases h:i=j
    · subst j
      rw [if_pos rfl]
      by_cases hh:b=c
      · subst c
        simp [norm,cardC]
      · rw [if_neg hh]
        simp_rw [dif]
        have hne : (tag b-tag c)*A i≠0 := by
          intro hzero
          apply hh
          exact hti (sub_eq_zero.mp ((hu i).mul_right_cancel (by simpa using hzero)))
        rw [nonzero_sum (cyclicChar R) (cyclicChar_sym R) (cyclicChar_sep R) _ hne]
        simp [hKR,Complex.ofReal_sub]
    · simp [h]
  · intro b c i j
    have he (x : J×K) :
        (W x:ℂ)*(Z x b i:ℂ)*(Z x c j:ℂ)=
        (H.weight x.1/(Fintype.card K:ℝ):ℝ)*
        (((H.phase x.1 i:ℂ)*(H.phase x.1 j:ℂ))*
         ((C x.2 b i:ℂ)*(C x.2 c j:ℂ))) := by simp [W,Z]; ring
    rw [show (∑ x : J×K,(W x:ℂ)*(Z x b i:ℂ)*(Z x c j:ℂ)) = _ from sum_congr rfl fun x _=>he x]
    rw [finite_factor H.weight (fun a=>(H.phase a i:ℂ)*(H.phase a j:ℂ))
        (fun k : K=>(C k b i:ℂ)*(C k c j:ℂ))]
    simp only [←mul_assoc,H.anomalous,zero_mul]

theorem markedPool_exists (hoN : Odd N) (hsq : Squarefree N) (hoR : Odd R) (hR : 1<R)
    [DecidableEq B] (tag : B→ZMod R) (hti : Function.Injective tag) :
    ∃ n : ℕ,Nonempty (Pool N B ((Fin n×Fin 2)×{k : ZMod R // k≠0}) (-1/((R:ℂ)-1))) := by
  obtain ⟨n,⟨H⟩⟩ := rootHaar_exists hoN
  exact ⟨n,⟨markedPool H hR tag hti (rootModMask R)
    (rootModMask_fibre R hoN hsq) (rootModMask_unit R hoR)⟩⟩

def sharedPool [DecidableEq B] (H : RootHaar N J) : Pool N B J 1 where
  weight:=H.weight
  phase:=fun j _ i=>H.phase j i
  nonneg:=H.nonneg
  mass:=H.mass
  harmonic:=fun a _=>H.harmonic a
  first:=fun _ i=>H.first i
  ordinary:=fun b c i j=>by simpa using H.ordinary i j
  anomalous:=fun _ _ i j=>H.anomalous i j

#print axioms sharedPool
#print axioms markedPool
#print axioms markedPool_exists
end CyclePilotExcessPool
