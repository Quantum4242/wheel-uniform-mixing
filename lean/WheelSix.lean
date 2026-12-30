import WheelEvenSeedLaw

noncomputable section
namespace WheelSix
open scoped BigOperators
open Finset AddChar WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelOddFamilies WheelLabelLaw WheelRootTag WheelEvenGrid WheelEvenSeedLaw
open CyclePilotCharacterWindow
set_option maxHeartbeats 2000000

def f (j:ZMod 6) : ZMod 12 := ([2,0,10,10,0,2]:List (ZMod 12))[j.val]!
theorem fibre2 : ∀ j:ZMod 6,∑ l:Fin 2,f (j+(l:ℕ) • (3:ZMod 6))=0 := by decide
theorem fibre3 : ∀ j:ZMod 6,∑ l:Fin 3,f (j+(l:ℕ) • (2:ZMod 6))=0 := by decide
theorem fibres (p:ℕ) (hp:p.Prime) (hd:p∣6) (j:ZMod 6) : ∑ l:Fin p,f (j+(l:ℕ) • ((6/p:ℕ):ZMod 6))=0 := by
  have hle:p≤6 := Nat.le_of_dvd (by decide) hd
  interval_cases p <;> first | contradiction | exact fibre2 j | exact fibre3 j
private theorem nonsquare : ¬ IsSquare (6+1:ℕ) := by
  rintro ⟨a,ha⟩
  have h:a≤2 := by by_contra! hh; nlinarith
  interval_cases a <;> norm_num at ha

def hq := WheelClockArithmetic.clock_sound nonsquare

def z (k:Fin 3) : ClockPhase 6 := WheelEvenGrid.atom (m:=3) (s:=3) (by decide) hq f fibres
  ((k.val:ZMod 6),k.val≠2)

private theorem qpos : 0<q 6 := by norm_num [q]
private theorem qne : (q 6:ℂ)≠0 := by exact_mod_cast qpos.ne'
private theorem zr : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(3:ℝ))
def ζ : ℂ := 1/2+(Real.sqrt 3:ℂ)/2*Complex.I
def ζbar : ℂ := 1/2-(Real.sqrt 3:ℂ)/2*Complex.I
private theorem zeta_two : ζ^2= -ζbar := by unfold ζ ζbar; linear_combination (-(1/4:ℂ))*zr + ((Real.sqrt 3:ℂ)^2/4)*(Complex.I_sq)
private theorem zeta_mul : ζ*ζbar=1 := by unfold ζ ζbar; linear_combination (1/4:ℂ)*zr - ((Real.sqrt 3:ℂ)^2/4)*Complex.I_sq
private theorem zeta_sum : ζ+ζbar=1 := by unfold ζ ζbar; ring
private theorem char2 : ZMod.stdAddChar (2:ZMod 12)=ζ := by
  rw [show (2:ZMod 12)=(2:ℤ) by decide,ZMod.stdAddChar_coe]
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat]
  rw [show (2:ℂ)*Real.pi*Complex.I*2/12 = (Real.pi/3:ℝ)*Complex.I by push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_three]
    simp [ζ]
  · rw [Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_three]
    simp [ζ]
private theorem char4 : ZMod.stdAddChar (4:ZMod 12) = -ζbar := by
  rw [show (4:ZMod 12)=2 • (2:ZMod 12) by decide,map_nsmul_eq_pow,char2,zeta_two]
private theorem char6 : ZMod.stdAddChar (6:ZMod 12) = -1 := WheelOddGridTrace.char_half (s:=3)
private theorem char8 : ZMod.stdAddChar (8:ZMod 12) = -ζ := by
  rw [show (8:ZMod 12)=6+2 by decide,map_add_eq_mul,char6,char2]; ring
private theorem char10 : ZMod.stdAddChar (10:ZMod 12) = ζbar := by
  rw [show (10:ZMod 12)=6+4 by decide,map_add_eq_mul,char6,char4]; ring

private theorem zero_coeff (h:ZMod 6) (b:Bool) :
    coefficients (WheelLabelLaw.atom (rootTag f 0) (psi (s:=3) h) b) (0:ZMod 6) =
      (if b then Complex.I else -Complex.I)*psi (s:=3) h 2/(q 6:ℂ) := by
  cases b <;> simp [coefficients,WheelLabelLaw.atom,qtag,rootTag,sign_coe,sign_inv_coe,char_coe,f]
  all_goals field_simp [qne] <;> ring

/-- The three allowed atoms at the odd sixth roots. The first and third
clock signs are opposite. The middle sign is immaterial for all lags. -/
def vec (k:Fin 3) (j:ZMod 6) : ℂ :=
  if k=0 then ([Complex.I*ζ/(q 6:ℂ),ζ,ζbar,-ζ,ζbar,ζ]:List ℂ)[j.val]!
  else if k=1 then ([-Complex.I/(q 6:ℂ),-1,-1,1,-1,-1]:List ℂ)[j.val]!
  else ([-Complex.I*ζbar/(q 6:ℂ),ζbar,ζ,-ζbar,ζ,ζbar]:List ℂ)[j.val]!

private theorem atomVec (k:Fin 3) (j:ZMod 6) : coefficients (z k).val j=vec k j := by
  by_cases hj:j=0
  · subst j
    change coefficients (WheelLabelLaw.atom (rootTag f 0) (psi (s:=3) (k.val:ZMod 6)) (decide (k.val≠2))) 0=_
    rw [zero_coeff,psi_apply]
    fin_cases k
    · change Complex.I*ZMod.stdAddChar (2:ZMod 12)/(q 6:ℂ)=Complex.I*ζ/(q 6:ℂ)
      rw [char2]
    · change Complex.I*ZMod.stdAddChar (6:ZMod 12)/(q 6:ℂ)= -Complex.I/(q 6:ℂ)
      rw [char6]; ring
    · change -Complex.I*ZMod.stdAddChar (10:ZMod 12)/(q 6:ℂ)= -Complex.I*ζbar/(q 6:ℂ)
      rw [char10]
  · change coefficients (WheelLabelLaw.atom (rootTag f 0) (psi (s:=3) (k.val:ZMod 6)) (decide (k.val≠2))) j=_
    rw [atom_nonzero _ _ _ _ hj,psi_apply]
    fin_cases k
    · fin_cases j
      · exact False.elim (hj rfl)
      · exact char2
      · exact char10
      · exact char8
      · exact char10
      · exact char2
    · fin_cases j
      · exact False.elim (hj rfl)
      · exact char6
      · exact char6
      · exact ZMod.stdAddChar.map_zero_eq_one
      · exact char6
      · exact char6
    · fin_cases j
      · exact False.elim (hj rfl)
      · exact char10
      · exact char2
      · exact char4
      · exact char2
      · exact char10

private theorem mean (d:ZMod 6) (hd:d≠0) :
    (∑ k:Fin 3,(1/3:ℂ)*lags (z k).val ⟨d,hd⟩)=
      if d.val%2=0 then -(2*(Real.sqrt 3:ℂ)/(3*(q 6:ℂ))) else 0 := by
  change (∑ k:Fin 3,(1/3:ℂ)*∑ j:ZMod 6,coefficients (z k).val (j+d)*starRingEnd ℂ (coefficients (z k).val j))=_
  simp_rw [atomVec]
  have he : (∑ k:Fin 3,(1/3:ℂ)*∑ j:ZMod 6,vec k (j+d)*starRingEnd ℂ (vec k j)) =
      ∑ k:Fin 3,(1/3:ℂ)*∑ j:Fin 6,vec k (ZMod.finEquiv 6 j+d)*starRingEnd ℂ (vec k (ZMod.finEquiv 6 j)) := by
    apply sum_congr rfl
    intro k _
    congr 1
  rw [he]
  fin_cases d
  · exact False.elim (hd rfl)
  all_goals simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  · change ((1/3:ℂ)*((ζ)*starRingEnd ℂ (Complex.I*ζ/(q 6:ℂ)) + ((ζbar)*starRingEnd ℂ (ζ) + ((-ζ)*starRingEnd ℂ (ζbar) + ((ζbar)*starRingEnd ℂ (-ζ) + ((ζ)*starRingEnd ℂ (ζbar) + ((Complex.I*ζ/(q 6:ℂ))*starRingEnd ℂ (ζ) + 0)))))) + ((1/3:ℂ)*((-1)*starRingEnd ℂ (-Complex.I/(q 6:ℂ)) + ((-1)*starRingEnd ℂ (-1) + ((1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (1) + ((-1)*starRingEnd ℂ (-1) + ((-Complex.I/(q 6:ℂ))*starRingEnd ℂ (-1) + 0)))))) + ((1/3:ℂ)*((ζbar)*starRingEnd ℂ (-Complex.I*ζbar/(q 6:ℂ)) + ((ζ)*starRingEnd ℂ (ζbar) + ((-ζbar)*starRingEnd ℂ (ζ) + ((ζ)*starRingEnd ℂ (-ζbar) + ((ζbar)*starRingEnd ℂ (ζ) + ((-Complex.I*ζbar/(q 6:ℂ))*starRingEnd ℂ (ζbar) + 0)))))) + 0)))=0
    simp [ζ,ζbar,map_div₀,Complex.conj_I,Complex.conj_ofReal]
    <;> field_simp [qne]
    <;> ring_nf <;> simp [Complex.I_sq,zr,map_ofNat] <;> ring
  · change ((1/3:ℂ)*((ζbar)*starRingEnd ℂ (Complex.I*ζ/(q 6:ℂ)) + ((-ζ)*starRingEnd ℂ (ζ) + ((ζbar)*starRingEnd ℂ (ζbar) + ((ζ)*starRingEnd ℂ (-ζ) + ((Complex.I*ζ/(q 6:ℂ))*starRingEnd ℂ (ζbar) + ((ζ)*starRingEnd ℂ (ζ) + 0)))))) + ((1/3:ℂ)*((-1)*starRingEnd ℂ (-Complex.I/(q 6:ℂ)) + ((1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (1) + ((-Complex.I/(q 6:ℂ))*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (-1) + 0)))))) + ((1/3:ℂ)*((ζ)*starRingEnd ℂ (-Complex.I*ζbar/(q 6:ℂ)) + ((-ζbar)*starRingEnd ℂ (ζbar) + ((ζ)*starRingEnd ℂ (ζ) + ((ζbar)*starRingEnd ℂ (-ζbar) + ((-Complex.I*ζbar/(q 6:ℂ))*starRingEnd ℂ (ζ) + ((ζbar)*starRingEnd ℂ (ζbar) + 0)))))) + 0)))=-(2*(Real.sqrt 3:ℂ)/(3*(q 6:ℂ)))
    simp [ζ,ζbar,map_div₀,Complex.conj_I,Complex.conj_ofReal]
    <;> field_simp [qne]
    <;> ring_nf <;> simp [Complex.I_sq,zr,map_ofNat] <;> ring
  · change ((1/3:ℂ)*((-ζ)*starRingEnd ℂ (Complex.I*ζ/(q 6:ℂ)) + ((ζbar)*starRingEnd ℂ (ζ) + ((ζ)*starRingEnd ℂ (ζbar) + ((Complex.I*ζ/(q 6:ℂ))*starRingEnd ℂ (-ζ) + ((ζ)*starRingEnd ℂ (ζbar) + ((ζbar)*starRingEnd ℂ (ζ) + 0)))))) + ((1/3:ℂ)*((1)*starRingEnd ℂ (-Complex.I/(q 6:ℂ)) + ((-1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (-1) + ((-Complex.I/(q 6:ℂ))*starRingEnd ℂ (1) + ((-1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (-1) + 0)))))) + ((1/3:ℂ)*((-ζbar)*starRingEnd ℂ (-Complex.I*ζbar/(q 6:ℂ)) + ((ζ)*starRingEnd ℂ (ζbar) + ((ζbar)*starRingEnd ℂ (ζ) + ((-Complex.I*ζbar/(q 6:ℂ))*starRingEnd ℂ (-ζbar) + ((ζbar)*starRingEnd ℂ (ζ) + ((ζ)*starRingEnd ℂ (ζbar) + 0)))))) + 0)))=0
    simp [ζ,ζbar,map_div₀,Complex.conj_I,Complex.conj_ofReal]
    <;> field_simp [qne]
    <;> ring_nf <;> simp [Complex.I_sq,zr,map_ofNat] <;> ring
  · change ((1/3:ℂ)*((ζbar)*starRingEnd ℂ (Complex.I*ζ/(q 6:ℂ)) + ((ζ)*starRingEnd ℂ (ζ) + ((Complex.I*ζ/(q 6:ℂ))*starRingEnd ℂ (ζbar) + ((ζ)*starRingEnd ℂ (-ζ) + ((ζbar)*starRingEnd ℂ (ζbar) + ((-ζ)*starRingEnd ℂ (ζ) + 0)))))) + ((1/3:ℂ)*((-1)*starRingEnd ℂ (-Complex.I/(q 6:ℂ)) + ((-1)*starRingEnd ℂ (-1) + ((-Complex.I/(q 6:ℂ))*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (1) + ((-1)*starRingEnd ℂ (-1) + ((1)*starRingEnd ℂ (-1) + 0)))))) + ((1/3:ℂ)*((ζ)*starRingEnd ℂ (-Complex.I*ζbar/(q 6:ℂ)) + ((ζbar)*starRingEnd ℂ (ζbar) + ((-Complex.I*ζbar/(q 6:ℂ))*starRingEnd ℂ (ζ) + ((ζbar)*starRingEnd ℂ (-ζbar) + ((ζ)*starRingEnd ℂ (ζ) + ((-ζbar)*starRingEnd ℂ (ζbar) + 0)))))) + 0)))=-(2*(Real.sqrt 3:ℂ)/(3*(q 6:ℂ)))
    simp [ζ,ζbar,map_div₀,Complex.conj_I,Complex.conj_ofReal]
    <;> field_simp [qne]
    <;> ring_nf <;> simp [Complex.I_sq,zr,map_ofNat] <;> ring
  · change ((1/3:ℂ)*((ζ)*starRingEnd ℂ (Complex.I*ζ/(q 6:ℂ)) + ((Complex.I*ζ/(q 6:ℂ))*starRingEnd ℂ (ζ) + ((ζ)*starRingEnd ℂ (ζbar) + ((ζbar)*starRingEnd ℂ (-ζ) + ((-ζ)*starRingEnd ℂ (ζbar) + ((ζbar)*starRingEnd ℂ (ζ) + 0)))))) + ((1/3:ℂ)*((-1)*starRingEnd ℂ (-Complex.I/(q 6:ℂ)) + ((-Complex.I/(q 6:ℂ))*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (1) + ((1)*starRingEnd ℂ (-1) + ((-1)*starRingEnd ℂ (-1) + 0)))))) + ((1/3:ℂ)*((ζbar)*starRingEnd ℂ (-Complex.I*ζbar/(q 6:ℂ)) + ((-Complex.I*ζbar/(q 6:ℂ))*starRingEnd ℂ (ζbar) + ((ζbar)*starRingEnd ℂ (ζ) + ((ζ)*starRingEnd ℂ (-ζbar) + ((-ζbar)*starRingEnd ℂ (ζ) + ((ζ)*starRingEnd ℂ (ζbar) + 0)))))) + 0)))=0
    simp [ζ,ζbar,map_div₀,Complex.conj_I,Complex.conj_ofReal]
    <;> field_simp [qne]
    <;> ring_nf <;> simp [Complex.I_sq,zr,map_ofNat] <;> ring

theorem late (B:ℝ) (hB:0≤B) : lateLaw 6 B := by
  apply negative_even (m:=3) (by decide) hq B hB z (fun _=>1/3) (by intro k; norm_num)
    (by norm_num [Fin.sum_univ_succ]) (2*Real.sqrt 3/(3*q 6)) (div_pos (by positivity) (mul_pos (by norm_num) qpos))
  intro d
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,Complex.real_smul,readout,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_mul]
  exact mean d.val d.property

#print axioms late
#print axioms mean
end WheelSix
