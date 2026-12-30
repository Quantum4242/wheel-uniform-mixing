import WheelSeedReadout

noncomputable section
namespace WheelSeedRotate
open scoped BigOperators
open Finset CyclePilotAxis WheelSeedReadout
variable {n s:ℕ} [NeZero n] [NeZero s]

def rotate (f:ZMod n→ZMod (4*s)) (u:ℕ) : ZMod n→ZMod (4*s) :=
  fun j=>f ((u:ZMod n)*j)

theorem rotate_zero (f:ZMod n→ZMod (4*s)) (u:ℕ) (h:f 0=1) : rotate f u 0=1 := by simp [rotate,h]

/-- The existing prime-fibre permutation lemma supplies soundness
for every unit permutation, with no repeated finite label tests. -/
theorem rotate_harmonic (f:ZMod n→ZMod (4*s)) (u:ℕ) (hu:u.Coprime n)
    (hf:∀ p:ℕ,p.Prime→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0) :
    ∀ p:ℕ,p.Prime→p∣n→∀ j,∑ l:Fin p,rotate f u (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0 := by
  intro p hp hd j
  have hpu : ¬p∣u := by
    intro h
    have hh := Nat.dvd_gcd h hd
    rw [hu] at hh
    exact hp.not_dvd_one hh
  obtain ⟨q,hq⟩ := hd
  rw [mul_comm p q] at hq
  subst n
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : q*p/p=q := Nat.mul_div_cancel q hp.pos
  simp only [hdiv,rotate,mul_add,nsmul_eq_mul]
  have he (l:Fin p) : (u:ZMod (q*p))*(l:ℕ)*(q:ZMod (q*p)) =
      (l:ℕ) • (((q*u:ℕ):ZMod (q*p))) := by push_cast; ring
  have hmass := scaled_top_fibre_sum p q u hp hpu f ((u:ZMod (q*p))*j)
  simp only [nsmul_eq_mul] at hmass
  have he' (l:Fin p) : (u:ZMod (q*p))*((l:ℕ):ZMod (q*p))*(q:ZMod (q*p)) =
      ((l:ℕ):ZMod (q*p))*((q*u:ℕ):ZMod (q*p)) := by push_cast; ring
  have hh (l:Fin p) : (u:ZMod (q*p))*(((l:ℕ):ZMod (q*p))*q)=
      ((l:ℕ):ZMod (q*p))*((q*u:ℕ):ZMod (q*p)) := by push_cast; ring
  simp_rw [hh]
  rw [hmass]
  simpa only [hdiv,nsmul_eq_mul] using hf p hp (dvd_mul_left p q) ((u:ZMod (q*p))*j)

theorem vtag_rotate (f:ZMod n→ZMod (4*s)) (u:ℕ) (hu:u.Coprime n) (j:ZMod n) :
    vtag (rotate f u) j=vtag f ((u:ZMod n)*j) := by
  have hunit : IsUnit (u:ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr hu
  have hz : (u:ZMod n)*j=0↔j=0 := by
    constructor
    · intro h; apply hunit.mul_left_cancel; simpa using h
    · rintro rfl; simp
  simp [vtag,rotate,hz,mul_neg]

theorem lagInt_rotate (f:ZMod n→ZMod (4*s)) (u:ℕ) (hu:u.Coprime n) (d:ZMod n) :
    lagInt (rotate f u) d=lagInt f ((u:ZMod n)*d) := by
  classical
  let e : ZMod n≃ZMod n := (Units.mulLeft (ZMod.unitOfCoprime u hu))
  have he (j:ZMod n) : e j=(u:ZMod n)*j := by simp [e,ZMod.coe_unitOfCoprime]
  have he0 (j:ZMod n) : e j=0↔j=0 := by
    rw [he]
    have hunit : IsUnit (u:ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr hu
    constructor
    · intro h; apply hunit.mul_left_cancel; simpa using h
    · rintro rfl; simp
  unfold lagInt
  have hh (j:ZMod n) : (if j=0∨j+d=0 then 1 else (s:ℤ))*
      WheelOddGridTrace.trace (vtag (rotate f u) (j+d)-vtag (rotate f u) j) =
      (if e j=0∨e j+(u:ZMod n)*d=0 then 1 else (s:ℤ))*
      WheelOddGridTrace.trace (vtag f (e j+(u:ZMod n)*d)-vtag f (e j)) := by
    rw [vtag_rotate _ _ hu,vtag_rotate _ _ hu,← he,← he]
    have ha : e (j+d)=e j+(u:ZMod n)*d := by simp [he,mul_add]
    rw [← ha]; simp only [he0]
  simp_rw [hh]
  exact e.sum_comp (fun j:ZMod n=> (if j=0∨j+(u:ZMod n)*d=0 then 1 else (s:ℤ))*WheelOddGridTrace.trace (vtag f (j+(u:ZMod n)*d)-vtag f j))

#print axioms rotate_harmonic
#print axioms lagInt_rotate
end WheelSeedRotate
