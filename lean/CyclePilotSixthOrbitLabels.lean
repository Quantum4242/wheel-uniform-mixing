import CyclePilotSixthOrbitRows
import CyclePilotPowerAxis

namespace CyclePilotSixthCertificate
open Finset AddChar CyclePilotFourier CyclePilotProjection CyclePilotAxis
variable {N : ℕ} [NeZero N]

/-- Multiplying all indices by a unit preserves a prime-fibre-zero
label, by the already verified top-fibre rescaling permutation. -/
theorem unit_fibre_zero {A : Type*} [AddCommGroup A] (f : ZMod N → A)
    (hf : ∀ p : ℕ, p.Prime → p∣N → ∀ j,
      ∑ l : Fin p,f (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (u : UnitIndex N) (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (j : ZMod N) :
    ∑ l : Fin p,f ((u:ZMod N)*(j+(l:ℕ) • ((N/p:ℕ):ZMod N)))=0 := by
  have hc : ¬ p∣(u:ZMod N).val :=
    hp.coprime_iff_not_dvd.mp ((ZMod.val_coe_unit_coprime u).symm.coprime_dvd_left hd)
  obtain ⟨q,hq⟩ := hd
  have hN : N=q*p := hq.trans (Nat.mul_comm p q)
  clear hq
  subst N
  let : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : q*p/p=q := Nat.mul_div_cancel q hp.pos
  rw [hdiv]
  calc
    _ = ∑ l : Fin p, f ((u:ZMod (q*p))*j+(l:ℕ) •
        ((q*(u:ZMod (q*p)).val:ℕ):ZMod (q*p))) := by
      apply sum_congr rfl
      intro l hl
      congr 1
      simp only [nsmul_eq_mul,Nat.cast_mul,ZMod.natCast_zmod_val]
      ring
    _ = ∑ l : Fin p, f ((u:ZMod (q*p))*j+(l:ℕ) • (q:ZMod (q*p))) :=
      scaled_top_fibre_sum p q _ hp hc f _
    _ = _ := by simpa only [hdiv] using hf p hp (dvd_mul_left _ _) ((u:ZMod (q*p))*j)

/-- A zero eigenvalue is preserved by unit multiplication: the doubled
character has exact order two, which any unit permutation preserves. -/
theorem zero_eigen_unit (u : UnitIndex N) (x : ZMod N) (hx : eigenvalue x=0) :
    eigenvalue ((u:ZMod N)*x)=0 := by
  change ZMod.stdAddChar x + ZMod.stdAddChar (-x)=0 at hx
  have hp : ZMod.stdAddChar x * ZMod.stdAddChar (-x)=1 := by
    rw [← map_add_eq_mul,add_neg_cancel,map_zero_eq_one]
  have hχ : ZMod.stdAddChar (x+x) = -1 := by
    rw [map_add_eq_mul]
    linear_combination ZMod.stdAddChar x * hx - hp
  have h2 : x+x≠0 := by
    intro h
    rw [h,map_zero_eq_one] at hχ
    norm_num at hχ
  have h4 : x+x+(x+x)=0 := by
    apply ZMod.injective_stdAddChar
    rw [map_add_eq_mul,hχ,map_zero_eq_one]
    norm_num
  let y := (u:ZMod N)*x
  have hy2 : y+y≠0 := by
    intro h
    change (u:ZMod N)*x + (u:ZMod N)*x=0 at h
    rw [← mul_add] at h
    exact h2 (u.isUnit.mul_left_cancel (by simpa using h))
  have hy4 : y+y+(y+y)=0 := by
    dsimp [y]
    rw [← mul_add,← mul_add,h4,mul_zero]
  have hzsq : ZMod.stdAddChar (y+y) * ZMod.stdAddChar (y+y)=1 := by
    rw [← map_add_eq_mul,hy4,map_zero_eq_one]
  have hzne : ZMod.stdAddChar (y+y)≠1 := by
    intro h
    apply hy2
    apply ZMod.injective_stdAddChar
    rwa [map_zero_eq_one]
  have hzneg : ZMod.stdAddChar (y+y) = -1 := by
    rcases mul_self_eq_one_iff.mp hzsq with h|h
    · exact (hzne h).elim
    · exact h
  have hp' : ZMod.stdAddChar y * ZMod.stdAddChar (-y)=1 := by
    rw [← map_add_eq_mul,add_neg_cancel,map_zero_eq_one]
  have hn : ZMod.stdAddChar y≠0 := by intro h; simp [h] at hp'
  have he : ZMod.stdAddChar y * (ZMod.stdAddChar y + ZMod.stdAddChar (-y))=0 := by
    rw [mul_add,← map_add_eq_mul,hzneg,hp']
    norm_num
  exact (mul_eq_zero.mp he).resolve_left hn

#print axioms unit_fibre_zero
#print axioms zero_eigen_unit
end CyclePilotSixthCertificate
