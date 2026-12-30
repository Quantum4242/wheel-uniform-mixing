import CyclePilotBalancedArrayMask
import CyclePilotBalancedMomentRows

/-! A balanced q-axis array and the actual legal finite scalar-character phase. -/
noncomputable section
namespace CyclePilotBalancedArray
open Finset AddChar CyclePilotPrimeIntroCRT CyclePilotRatioResidue CyclePilotWeightedReflection
open CyclePilotBalancedArrayMask CyclePilotBalancedMoment CyclePilotProductCharacters CyclePilotPhaseCriterion CyclePilotCorrelation
variable {m q : ℕ} [NeZero m] [Fact q.Prime]

variable {n : ℕ} [NeZero (m*q)]

def atomHom (a : U q×V q n) : (ZMod q×V q n)→+Additive Circle where
  toFun x := Additive.ofMul (cyclicChar q a.1.val x.1 * piChar a.2 x.2)
  map_zero' := by
    apply Additive.toMul.injective
    change cyclicChar q a.1.val 0 * piChar a.2 0 = 1
    simp
  map_add' x y := by
    apply Additive.toMul.injective
    change cyclicChar q a.1.val (x.1+y.1)*piChar a.2 (x.2+y.2)=
      (cyclicChar q a.1.val x.1 * piChar a.2 x.2)*(cyclicChar q a.1.val y.1 * piChar a.2 y.2)
    simp only [map_add_eq_mul]
    ac_rfl

def phase (hc : m.Coprime q) (f : ZMod m→ZMod q→ZMod q) (C : ZMod m→V q n)
    (a : U q×V q n) (j : ZMod (m*q)) : Circle :=
  atom f C a (crt hc j).1 (crt hc j).2

theorem phase_legal (hm : 1<m) (ho : Odd (m*q)) (hc : m.Coprime q)
    (f : ZMod m→ZMod q→ZMod q) (C : ZMod m→V q n)
    (hf : ∀ i b,f (-i) (-b)=f i b) (hfc : ∀ b,Harmonic (fun i=>f i b))
    (hfr : ∀ i,∑ b,f i b=0)
    (hCc : ∀ k,Harmonic (fun i=>C i k)) (hCr : ∀ i,C (-i)=C i)
    (a : U q×V q n) : legal lam (phase hc f C a) := by
  classical
  let F' (i : ZMod m) (b : ZMod q) := atomHom a (f i b,C i)
  have he : phase hc f C a = fun j=>(F' (crt hc j).1 (crt hc j).2).toMul := rfl
  rw [he]
  apply column_array_legal hm (Fact.out : q.Prime) ho hc F'
  · intro i b
    dsimp [F']
    rw [hf,hCr]
  · intro b p hp hd i
    dsimp [F']
    rw [← map_sum]
    have hz : (∑ l : Fin p,(f (i+(l:ℕ) • ((m/p:ℕ):ZMod m)) b,
        C (i+(l:ℕ) • ((m/p:ℕ):ZMod m))))=0 := by
      apply Prod.ext
      · simpa [Prod.fst_sum] using hfc b p hp hd i
      · funext k
        simpa [Prod.snd_sum,Finset.sum_apply] using hCc k p hp hd i
    rw [hz,map_zero]
  · intro i
    dsimp [F']
    rw [← map_sum]
    have hz : (∑ b : ZMod q,(f i b,C i))=0 := by
      apply Prod.ext
      · simpa [Prod.fst_sum] using hfr i
      · funext k
        simp [Prod.snd_sum,Finset.sum_apply,ZMod.card,nsmul_eq_mul]
    rw [hz,map_zero]

theorem phase_reflect (hc : m.Coprime q) (f : ZMod m→ZMod q→ZMod q) (C : ZMod m→V q n)
    (hf : ∀ i b,f (-i) (-b)=f i b) (hCr : ∀ i,C (-i)=C i)
    (a : U q×V q n) (j : ZMod (m*q)) :
    phase hc f C a (-j)=phase hc f C a j := by
  simp [phase,atom,map_neg,hf,hCr]

#print axioms phase_legal
#print axioms phase_reflect
end CyclePilotBalancedArray
