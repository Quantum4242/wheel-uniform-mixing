import CyclePilotSixthFastCount

namespace CyclePilotSixthCertificate
open Finset
variable {N : ℕ} [NeZero N]

/-- Twice the imaginary part divided by √3, at sixth roots. -/
def sinScale (a : ZMod 6) : ℤ :=
  match a.val with | 0=>0 | 1=>1 | 2=>1 | 3=>0 | 4=>-1 | _=>-1

theorem cos2_diff (u v : ZMod 6) :
    2*cos2 (u-v)=cos2 u*cos2 v + 3*sinScale u*sinScale v := by decide +revert

def residueReal (v : ℕ) [NeZero v] (A : ZMod N → ZMod 6) (r : ZMod v) : ℤ :=
  ∑ k : Fin (N/v), cos2 (A ((r.val+v*k.val:ℕ):ZMod N))

def residueImag (v : ℕ) [NeZero v] (A : ZMod N → ZMod 6) (r : ZMod v) : ℤ :=
  ∑ k : Fin (N/v), sinScale (A ((r.val+v*k.val:ℕ):ZMod N))

/-- Twice the aggregated integer atom row, evaluated by two signed
linear scans per residue and a sum of two integer squares. -/
def fastBucket2 (v : ℕ) [NeZero v] (A : ZMod N → ZMod 6) : ℤ :=
  ∑ r : ZMod v, ((residueReal v A r)^2+3*(residueImag v A r)^2)

theorem fastBucket2_eq (v : ℕ) [NeZero v] (hv : v∣N) (A : ZMod N → ZMod 6) :
    fastBucket2 v A = 2 * ∑ h : ZMod N, if v∣h.val.gcd N then atomRow A h else 0 := by
  rw [← fastBucket_eq v hv A]
  unfold fastBucket2 fastBucket
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  have hre : residueReal v A r = ∑ u, fastCount v A r u * cos2 u :=
    sum_by_count (fun k : Fin (N/v) => A ((r.val+v*k.val:ℕ):ZMod N)) cos2
  have him : residueImag v A r = ∑ u, fastCount v A r u * sinScale u :=
    sum_by_count (fun k : Fin (N/v) => A ((r.val+v*k.val:ℕ):ZMod N)) sinScale
  rw [hre,him,pow_two,pow_two,sum_mul_sum,sum_mul_sum]
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  rw [show 2 * (fastCount v A r u * fastCount v A r s * cos2 (u-s)) =
      fastCount v A r u * fastCount v A r s * (2*cos2 (u-s)) by ring, cos2_diff]
  ring

/-- Zero-frequency correlation kernel count, evaluated in one scan
over vertices: each vertex contributes displacement 0 and possibly
its additional reflection displacement -x-x. -/
def zeroKernelFast (v : ℕ) : ℤ :=
  ∑ x : ZMod N, (2 + if -x-x≠0 ∧ v∣(-x-x).val.gcd N then 2 else 0)

theorem zeroKernelFast_eq (v : ℕ) (hv : v∣N) :
    (∑ h : ZMod N, if v∣h.val.gcd N then zeroCount h else 0) =
      zeroKernelFast (N:=N) v := by
  classical
  unfold zeroKernelFast
  calc
    _ = ∑ h : ZMod N, ∑ x : ZMod N, if v∣h.val.gcd N then
          (if x+h=x ∨ x+h= -x then (2:ℤ) else 0) else 0 := by
      apply sum_congr rfl
      intro h hh
      by_cases he : v∣h.val.gcd N <;> simp [zeroCount,he]
    _ = ∑ x : ZMod N, ∑ h : ZMod N, if v∣h.val.gcd N then
          (if x+h=x ∨ x+h= -x then (2:ℤ) else 0) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      have hdecomp (h : ZMod N) :
          (if v∣h.val.gcd N then (if x+h=x ∨ x+h= -x then (2:ℤ) else 0) else 0) =
            (if h=0 then 2 else 0) +
              (if h= -x-x then (if h≠0 ∧ v∣h.val.gcd N then 2 else 0) else 0) := by
        have h₁ : x+h=x ↔ h=0 := by simp
        have h₂ : x+h= -x ↔ h= -x-x := by constructor <;> intro hh <;> linear_combination hh
        simp only [h₁,h₂]
        by_cases h0 : h=0
        · subst h
          simp [hv]
        · by_cases he : h= -x-x
          · have hz : -x-x≠0 := he ▸ h0
            simp [he,hz]
          · simp [h0,he]
      simp_rw [hdecomp]
      rw [sum_add_distrib]
      simp

variable {J : Type*} [Fintype J]

/-- Twice the divisor kernel aggregate of the integer base row,
using signed phase scans and the one-scan zero-frequency count. -/
def fastAggregate2 (v : ℕ) [NeZero v] (t : J → ZMod N → ZMod 6)
    (W : J → ℤ) (D : ℤ) : ℤ :=
  (∑ a,W a * fastBucket2 v (t a)) + 2*D*zeroKernelFast (N:=N) v

theorem fastAggregate2_eq (v : ℕ) [NeZero v] (hv : v∣N)
    (t : J → ZMod N → ZMod 6) (W : J → ℤ) (D : ℤ) :
    fastAggregate2 v t W D =
      2 * ∑ h : ZMod N, if v∣h.val.gcd N then baseRow t W D h else 0 := by
  classical
  unfold fastAggregate2
  simp_rw [fastBucket2_eq v hv]
  rw [← zeroKernelFast_eq v hv]
  have hsplit (h : ZMod N) :
      (if v∣h.val.gcd N then baseRow t W D h else 0) =
        (∑ a,if v∣h.val.gcd N then W a*atomRow (t a) h else 0) +
        D*(if v∣h.val.gcd N then zeroCount h else 0) := by
    by_cases he : v∣h.val.gcd N <;> simp [baseRow,he]
  simp_rw [hsplit]
  rw [sum_add_distrib,← mul_sum,sum_comm,mul_add]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [show W a * (2 * ∑ h : ZMod N, if v∣h.val.gcd N then atomRow (t a) h else 0) =
      2 * (W a * ∑ h : ZMod N, if v∣h.val.gcd N then atomRow (t a) h else 0) by ring]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro h hh
    by_cases he : v∣h.val.gcd N <;> simp [he]
  · ring

#print axioms zeroKernelFast_eq
#print axioms fastAggregate2_eq

#print axioms cos2_diff
#print axioms fastBucket2_eq
end CyclePilotSixthCertificate
