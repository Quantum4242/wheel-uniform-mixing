import WheelRootTag

noncomputable section
namespace WheelOddGridTrace
open scoped BigOperators
open Finset AddChar
variable {s:ℕ} [NeZero s]

def oddExp (j:ZMod (2*s)) : ZMod (4*s) := ((2*j.val+1:ℕ):ZMod (4*s))

def trace (t:ZMod (4*s)) : ℤ :=
  if t=0 then 1 else if t=(2*s:ℕ) then -1 else 0

private theorem sPos : 0<s := Nat.pos_of_ne_zero (NeZero.ne s)

private theorem char_nat {N:ℕ} [NeZero N] (k:ℕ) : ZMod.stdAddChar (k:ZMod N)=Complex.exp (2*Real.pi*Complex.I*k/N) := by
  simpa using ZMod.stdAddChar_coe (N:=N) (k:ℤ)

theorem char_half : ZMod.stdAddChar ((2*s:ℕ):ZMod (4*s))=(-1:ℂ) := by
  have hs:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  rw [char_nat]
  push_cast
  rw [show (2:ℂ)*Real.pi*Complex.I*(2*s)/(4*s)=Real.pi*Complex.I by field_simp; ring,
    Complex.exp_pi_mul_I]

/-- Odd powers are one coset of the even subgroup. This identity
replaces a full Ramanujan-sum calculation by ordinary Fourier
orthogonality on ZMod (2s). -/
theorem character_factor (j:ZMod (2*s)) (t:ZMod (4*s)) :
    ZMod.stdAddChar (oddExp j*t) =
      ZMod.stdAddChar t * ZMod.stdAddChar (j*(t.val:ZMod (2*s))) := by
  have hs:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  have h1 : oddExp j*t=(((2*j.val+1)*t.val:ℕ):ZMod (4*s)) := by
    unfold oddExp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  have h2 : j*(t.val:ZMod (2*s))=((j.val*t.val:ℕ):ZMod (2*s)) := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  have ht : ZMod.stdAddChar t = Complex.exp (2*Real.pi*Complex.I*t.val/(4*s:ℕ)) := by
    have hh := char_nat (N:=4*s) t.val
    simpa only [ZMod.natCast_zmod_val] using hh
  rw [h1,h2,char_nat,char_nat,ht]
  rw [← Complex.exp_add]
  push_cast
  congr 1
  field_simp
  ring

theorem cast_half_zero (t:ZMod (4*s)) :
    (t.val:ZMod (2*s))=0 ↔ t=0∨t=((2*s:ℕ):ZMod (4*s)) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff t.val (2*s)).mp h
    have ht := ZMod.val_lt t
    have hs:=sPos (s:=s)
    have hk2:k<2 := by
      by_contra! h
      have hh:=Nat.mul_le_mul_left (2*s) h
      rw [← hk] at hh
      omega
    have he:k=0∨k=1 := by omega
    rcases he with h|h
    · left; apply (ZMod.val_eq_zero t).mp; simp [hk,h]
    · right
      rw [← ZMod.natCast_zmod_val t,hk,h,mul_one]
  · rintro (rfl|h)
    · simp
    · rw [h,ZMod.val_natCast_of_lt (by have hs:=sPos (s:=s); omega : 2*s<4*s)]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)

/-- Exact signed integer trace for the whole odd coset. -/
theorem odd_grid_trace (t:ZMod (4*s)) :
    ∑ j:ZMod (2*s), ZMod.stdAddChar (oddExp j*t) =
      ((2*s:ℕ):ℂ)*(trace t:ℂ) := by
  classical
  simp_rw [character_factor]
  rw [← mul_sum,AddChar.sum_mulShift (t.val:ZMod (2*s)) (ZMod.isPrimitive_stdAddChar _)]
  simp only [ZMod.card,cast_half_zero]
  by_cases h:t=0
  · simp [trace,h]
  · by_cases h':t=((2*s:ℕ):ZMod (4*s))
    · rw [if_pos (Or.inr h'),trace,if_neg h,if_pos h',h',char_half]; push_cast; ring
    · rw [if_neg (by exact not_or.mpr ⟨h,h'⟩),trace,if_neg h,if_neg h']; simp

theorem odd_grid_mean (t:ZMod (4*s)) :
    ∑ j:ZMod (2*s), (1/(2*(s:ℂ)))*ZMod.stdAddChar (oddExp j*t)=(trace t:ℂ) := by
  rw [← mul_sum,odd_grid_trace]
  push_cast
  have hs:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  field_simp

theorem odd_char_clock (j:ZMod (2*s)) :
    ZMod.toCircle (oddExp j*((s:ℕ):ZMod (4*s)))∈WheelPhaseLaw.clockSet := by
  apply (WheelHaar.clock_sq _).mpr
  apply Subtype.ext
  change ((ZMod.toCircle (oddExp j*((s:ℕ):ZMod (4*s))):ℂ)^2)=(-1:ℂ)
  rw [← ZMod.stdAddChar_apply,← map_nsmul_eq_pow]
  have he : (2:ℕ) • (oddExp j*((s:ℕ):ZMod (4*s)))= ((2*s:ℕ):ZMod (4*s)) := by
    unfold oddExp
    rw [nsmul_eq_mul]
    push_cast
    have hz : (4:ZMod (4*s))*s=0 := by
      exact_mod_cast (ZMod.natCast_self (4*s))
    calc
      _ = (4*s:ZMod (4*s))*j.val+2*s := by ring
      _ = _ := by rw [hz,zero_mul,zero_add]
  rw [he,char_half]

#print axioms odd_grid_trace
#print axioms odd_grid_mean
#print axioms odd_char_clock
end WheelOddGridTrace
