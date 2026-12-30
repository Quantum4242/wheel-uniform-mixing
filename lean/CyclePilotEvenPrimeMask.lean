import CyclePilotFullRootDecode
import CyclePilotFourfoldCosine

/-! Reflection-even harmonic integer unit masks on odd prime axes.
Every reflected pair carries the same sign, and the center has magnitude
two or four. These masks remain units in every odd cyclic target. -/
open scoped BigOperators
namespace CyclePilotEvenRoot
open Finset CyclePilotPrimePowerPhysical CyclePilotFourfoldCosine CyclePilotResidueBlock CyclePilotAxis CyclePilotFullRootLabel

def unitSign (r : ℕ) : ℤ := if r%2=0 then -1 else 1

theorem unitSign_sum (h : ℕ) :
    ∑ r ∈ Finset.range h, unitSign (r+1) = if h%2=0 then 0 else 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ,ih]
    unfold unitSign
    split_ifs <;> omega

def maskAt (h r : ℕ) : ℤ :=
    if r=0 then (if h%2=0 then 4 else -2)
    else if h%2=0 ∧ r=1 then -1 else unitSign r

theorem maskAt_sum (h : ℕ) (hh : 0<h) :
    maskAt h 0 + 2*∑ r ∈ Finset.range h, maskAt h (r+1)=0 := by
  by_cases he : h%2=0
  · have hmask (r : ℕ) : maskAt h (r+1) = unitSign (r+1)-(if r=0 then 2 else 0) := by
      by_cases hr : r=0
      · simp [maskAt,he,hr,unitSign]
      · have hn : r+1≠1 := by omega
        simp [maskAt,he,hr,hn]
    simp_rw [hmask,sum_sub_distrib]
    rw [unitSign_sum,if_pos he]
    simp [maskAt,he,hh]
  · have hmask (r : ℕ) : maskAt h (r+1)=unitSign (r+1) := by simp [maskAt,he]
    simp_rw [hmask]
    rw [unitSign_sum,if_neg he]
    simp [maskAt,he]

theorem maskAt_signed (h r : ℕ) : SignedPowerTwo (maskAt h r) := by
  unfold maskAt unitSign
  split_ifs <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩

def evenPrimeMask {p : ℕ} (a : ZMod p) : ℤ :=
  maskAt ((p-1)/2) (representative a)

theorem evenPrimeMask_signed {p : ℕ} (a : ZMod p) : SignedPowerTwo (evenPrimeMask a) :=
  maskAt_signed _ _

theorem evenPrimeMask_reflect {p : ℕ} [NeZero p] (a : ZMod p) :
    evenPrimeMask (-a)=evenPrimeMask a := by
  have hc := ZMod.val_lt a
  unfold evenPrimeMask representative
  rw [val_neg_reflect]
  unfold CyclePilotReduction.reflectExponent
  by_cases hz : a.val=0
  · simp [hz]
  · rw [if_neg hz,show p-(p-a.val)=a.val by omega,min_comm]

theorem evenPrimeMask_sum {p : ℕ} [NeZero p] (hp : 3≤p) (ho : Odd p) :
    ∑ a : ZMod p,evenPrimeMask a=0 := by
  obtain ⟨h,rfl⟩ := ho
  have hh : 0<h := by omega
  have he : (2*h+1-1)/2=h := by omega
  simp only [evenPrimeMask,he]
  calc
    _ = ∑ j : Fin (2*h+1), maskAt h (min j.val (2*h+1-j.val)) :=
      Fintype.sum_equiv (ZMod.finEquiv (2*h+1)).toEquiv.symm _ _ (by intro c; rfl)
    _ = ∑ j ∈ Finset.range (2*h+1), maskAt h (min j (2*h+1-j)) :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ=>maskAt h (min j (2*h+1-j))) (2*h+1)
    _ = 0 := by
      rw [show 2*h+1=(h+1)+h by omega,Finset.sum_range_add]
      have he₁ : ∑ j ∈ Finset.range (h+1), maskAt h (min j ((h+1+h)-j)) =
          ∑ j ∈ Finset.range (h+1), maskAt h j := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_left (by omega)]
      have he₂ : ∑ j ∈ Finset.range h, maskAt h (min (h+1+j) ((h+1+h)-(h+1+j))) =
          ∑ j ∈ Finset.range h, maskAt h (h-j) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [min_eq_right (by omega),show (h+1+h)-(h+1+j)=h-j by omega]
      rw [he₁,he₂,Finset.sum_range_succ']
      have href : ∑ j ∈ Finset.range h, maskAt h (h-j) =
          ∑ j ∈ Finset.range h, maskAt h (j+1) := by
        rw [← Finset.sum_range_reflect (fun j=>maskAt h (j+1)) h]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show h-j=h-1-j+1 by omega]
      rw [href]
      have := maskAt_sum h hh
      linarith

#print axioms evenPrimeMask_reflect
#print axioms evenPrimeMask_signed
#print axioms evenPrimeMask_sum
end CyclePilotEvenRoot

