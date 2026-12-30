import CyclePilotPrimePowerSigned
import CyclePilotCharacterWindow

/-! Signed decomposition of the physical twice-odd spectrum. -/
noncomputable section
namespace CyclePilotDoubleOddSpectrum
open scoped BigOperators
open Finset CyclePilotFourier CyclePilotCorrelation CyclePilotOddGapCount
open CyclePilotPrimePowerPhysical CyclePilotPrimePowerSigned
variable {m : ℕ} [NeZero m] [NeZero (2*m)]

/-- The parity sign attached to a physical Fourier coordinate. -/
def paritySign (x : ZMod (2*m)) : ℤ := if x.val % 2 = 0 then 1 else -1

/-- Natural representative of the odd-cycle coordinate paired to x. -/
def oddPartNat (x : ZMod (2*m)) : ℕ :=
  if x.val % 2 = 0 then x.val / 2
  else if x.val < m then (x.val + m) / 2 else (x.val-m)/2

def oddPart (x : ZMod (2*m)) : ZMod m := (oddPartNat x : ℕ)

theorem oddPartNat_lt (x : ZMod (2*m)) : oddPartNat x < m := by
  have hx := ZMod.val_lt x
  unfold oddPartNat
  split
  · omega
  · split <;> omega

/-- Actual physical real eigenvalue is the signed odd-part eigenvalue. -/
theorem lam_signed (hm : Odd m) (x : ZMod (2*m)) :
    lam x = paritySign x • lam (oddPart x) := by
  have hx := ZMod.val_lt x
  have hmpos : 0 < m := NeZero.pos m
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  have hv := oddPartNat_lt x
  rw [lam_cos, lam_cos, oddPart, ZMod.val_natCast_of_lt hv]
  have hmod : m % 2 = 1 := by obtain ⟨r, hr⟩ := hm; omega
  unfold paritySign oddPartNat
  split_ifs with h h'
  · have hn : 2*(x.val/2)=x.val := by omega
    have hnR : (2:ℝ)*(↑(x.val/2):ℝ)=x.val := by exact_mod_cast hn
    simp only [one_zsmul]
    have he : 2*Real.pi*(↑x.val:ℝ)/(↑(2*m):ℝ) =
        2*Real.pi*(↑(x.val/2):ℝ)/(m:ℝ) := by
      push_cast
      rw [← hnR]
      field_simp
      <;> ring
    rw [he]
  · have hn : 2*((x.val+m)/2)=x.val+m := by omega
    have hnR : (2:ℝ)*(↑((x.val+m)/2):ℝ)=x.val+m := by exact_mod_cast hn
    simp only [neg_smul, one_zsmul]
    have he : 2*Real.pi*(↑x.val:ℝ)/(↑(2*m):ℝ) =
        2*Real.pi*(↑((x.val+m)/2):ℝ)/(m:ℝ)-Real.pi := by
      push_cast
      field_simp
      nlinarith
    rw [he, Real.cos_sub_pi]
    ring
  · have hn : 2*((x.val-m)/2)+m=x.val := by omega
    have hnR : (2:ℝ)*(↑((x.val-m)/2):ℝ)+m=x.val := by exact_mod_cast hn
    simp only [neg_smul, one_zsmul]
    have he : 2*Real.pi*(↑x.val:ℝ)/(↑(2*m):ℝ) =
        2*Real.pi*(↑((x.val-m)/2):ℝ)/(m:ℝ)+Real.pi := by
      push_cast
      field_simp
      nlinarith
    rw [he, Real.cos_add_pi]
    ring

/-- The signed physical label preserves genuine integer relations in the
twice-odd-prime-power spectrum. -/
theorem doublePrimePower_sound {h k : ℕ} [NeZero ((2*h+1)^(k+1))]
    [NeZero (2*((2*h+1)^(k+1)))] (hp : Nat.Prime (2*h+1)) :
    CyclePilotCharacterWindow.sound
      (fun x : ZMod (2*((2*h+1)^(k+1))) => lam x)
      (fun x => paritySign x • (primePowerLabel (oddPart x), (1 : ZMod (2*h+1)))) := by
  intro w hw
  have ho : Odd ((2*h+1)^(k+1)) := (show Odd (2*h+1) from ⟨h, by ring⟩).pow
  apply signed_word_relation hp oddPart paritySign w
  simp_rw [← lam_signed ho]
  simpa [CyclePilotCharacterWindow.freq, zsmul_eq_mul] using hw

#print axioms oddPartNat_lt
#print axioms lam_signed
#print axioms doublePrimePower_sound
end CyclePilotDoubleOddSpectrum
