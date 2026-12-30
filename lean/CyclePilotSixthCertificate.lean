import CyclePilotGeneralPairPhaseReadout
import CyclePilotRealIff

/-! An exact integer verifier for sixth-root phase certificates,
with strict Haar slack 1/100. -/
noncomputable section
namespace CyclePilotSixthCertificate
open Finset CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotGeneralPairPhaseReadout

def cos2 (a : ZMod 6) : ℤ :=
  match a.val with
  | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1

theorem cos2_correct (a : ZMod 6) : (cos2 a : ℝ) =
    2 * (ZMod.stdAddChar a).re := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  unfold cos2
  have ha := ZMod.val_lt a
  interval_cases a.val
  · norm_num
  · norm_num
    rw [show 2 * Real.pi * (1/6) = Real.pi/3 by ring,Real.cos_pi_div_three]
    norm_num
  · norm_num
    rw [show 2 * Real.pi * (1/3) = Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  · norm_num
    rw [show 2 * Real.pi * (1/2) = Real.pi by ring,Real.cos_pi]
    norm_num
  · norm_num
    rw [show 2 * Real.pi * (2/3) = 2*Real.pi-(Real.pi-Real.pi/3) by ring,
      Real.cos_two_pi_sub,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  · norm_num
    rw [show 2 * Real.pi * (5/6) = 2*Real.pi-Real.pi/3 by ring,
      Real.cos_two_pi_sub,Real.cos_pi_div_three]
    norm_num

theorem cos2_neg (a : ZMod 6) : cos2 (-a) = cos2 a := by decide +revert

def dot {d : ℕ} (u v : Fin d → ZMod 6) : ZMod 6 := ∑ i,u i*v i

def dotHom {d : ℕ} (u : Fin d → ZMod 6) : (Fin d → ZMod 6) →+ ZMod 6 where
  toFun := dot u
  map_zero' := by simp [dot]
  map_add' := by intro x y; simp [dot,mul_add,sum_add_distrib]

def chr {d : ℕ} (u : Fin d → ZMod 6) : AddChar (Fin d → ZMod 6) Circle :=
  ZMod.toCircle.compAddMonoidHom (dotHom u)

theorem chr_correct {d : ℕ} (u v : Fin d → ZMod 6) :
    (cos2 (dot u v) : ℝ) = 2 * (ch (chr u) v).re := cos2_correct _

variable {N d : ℕ} [NeZero N] {J : Type*} [Fintype J]

def weighted (f : ZMod N → Fin d → ZMod 6) (u : J → Fin d → ZMod 6)
    (W : J → ℤ) (x y : ZMod N) : ℤ :=
  ∑ j,W j*cos2 (dot (u j) (f x-f y))

def row (f : ZMod N → Fin d → ZMod 6) (u : J → Fin d → ZMod 6)
    (W : J → ℤ) (D : ℤ) (h : ZMod N) : ℤ :=
  (∑ x,weighted f u W (x+h) x) + D*(∑ x,if x+h=x ∨ x+h= -x then 2 else 0)

theorem weighted_sym (f : ZMod N → Fin d → ZMod 6) (u : J → Fin d → ZMod 6)
    (W : J → ℤ) (x y : ZMod N) : weighted f u W x y = weighted f u W y x := by
  unfold weighted
  apply sum_congr rfl
  intro j hj
  rw [show dot (u j) (f x-f y) = -dot (u j) (f y-f x) by
    change dotHom (u j) (f x-f y) = -dotHom (u j) (f y-f x)
    rw [map_sub,map_sub,neg_sub]]
  rw [cos2_neg]

/-- Integer row equations, plus the local exact relation tests,
imply physical finite chosen-time UAM. -/
theorem finiteUniform_integer_certificate (hn : 3 ≤ N)
    (f : ZMod N → Fin d → ZMod 6) (u : J → Fin d → ZMod 6)
    (W : J → ℤ) (D : ℤ)
    (hs : ∀ j,f (-j)=f j)
    (hf : ∀ p : ℕ, p.Prime → p∣N → ∀ j,
      ∑ l : Fin p, f (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hz : ∀ j,CyclePilotFourier.eigenvalue j=0 → f j=0)
    (hD : 0<D) (hW : ∀ j,0≤W j) (hWs : ∑ j,W j=99*D)
    (hrow : ∀ h : ZMod N,h ≠ 0 → row f u W D h=0) :
    ∃ (T : List ℝ) (w : ℝ → ℝ), T ≠ [] ∧ (∀ t ∈ T, 0<t) ∧
      (∀ t ∈ T, 0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod N,
        (T.map (fun t => w t * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/N := by
  classical
  have hsound : sound (fun x : ZMod N=>lam x) f := by
    intro w hw
    apply (CyclePilotProjection.real_relation_all_orders_iff (by omega) f).2 ⟨hs,hf,hz⟩ w
    simp_rw [eigenvalue_real]
    exact_mod_cast hw
  have hDR : (0:ℝ)<D := by exact_mod_cast hD
  let q : J → ℝ := fun j => (W j:ℝ)/(99*(D:ℝ))
  have hq (j : J) : 0≤q j := by
    have h : (0:ℝ) ≤ W j := by exact_mod_cast hW j
    dsimp [q]
    positivity
  have hqsum : ∑ j,q j=1 := by
    have hh : ∑ j,(W j:ℝ)=99*(D:ℝ) := by exact_mod_cast hWs
    simp only [q,← sum_div,hh]
    exact div_self (by positivity)
  let tp : ZMod N→ZMod N→ℝ := fun x y => (weighted f u W x y:ℝ)/(200*(D:ℝ))
  have ht (x y : ZMod N) : (1-(1/100:ℝ))*∑ j,q j*(ch (chr (u j)) (f x-f y)).re=tp x y := by
    have ht' : (weighted f u W x y:ℝ)=∑ j,(W j:ℝ)*2*(ch (chr (u j)) (f x-f y)).re := by
      simp only [weighted,Int.cast_sum,Int.cast_mul,chr_correct,mul_assoc]
    dsimp only [tp,q]
    rw [ht']
    rw [mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro j hj
    field_simp
    <;> ring
  have hzero (x y : ZMod N) (hxy : x=y ∨ x= -y) : tp x y=99/100 := by
    have he : f x=f y := by rcases hxy with h|h <;> rw [h] <;> simp [hs]
    have hc : (weighted f u W x y) = 198*D := by
      simp [weighted, he, dot, cos2,← sum_mul,hWs]
      ring
    dsimp only [tp]
    rw [hc]
    push_cast
    field_simp
    norm_num
  apply finiteUniform_pair_target hn f hsound (fun j=>chr (u j)) q hq hqsum
    (1/100) (by norm_num) (by norm_num) tp
  · intro x y
    simp [tp,weighted_sym f u W x y]
  · intro x y _
    exact ht x y
  · intro h hh
    have hr := hrow h hh
    have hrR : (∑ x:ZMod N,(weighted f u W (x+h) x:ℝ)) +
      (D:ℝ)*(∑ x:ZMod N,if x+h=x ∨ x+h= -x then (2:ℝ) else 0)=0 := by
      unfold row at hr
      exact_mod_cast hr
    have he (x : ZMod N) :
        (if lam (x+h)=lam x then (1:ℝ) else tp (x+h) x) =
          tp (x+h) x + (if x+h=x ∨ x+h= -x then (1/100:ℝ) else 0) := by
      simp only [lam_eq_iff]
      split_ifs with hx
      · rw [hzero _ _ hx]; norm_num
      · ring
    simp_rw [he]
    rw [sum_add_distrib]
    simp only [tp,← sum_div]
    have hI : (∑ x:ZMod N,if x+h=x ∨ x+h= -x then (2:ℝ) else 0) =
        200*(∑ x:ZMod N,if x+h=x ∨ x+h= -x then (1/100:ℝ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      split_ifs <;> norm_num
    rw [hI] at hrR
    field_simp
    linarith

#print axioms cos2_correct
#print axioms chr_correct
#print axioms finiteUniform_integer_certificate
end CyclePilotSixthCertificate
