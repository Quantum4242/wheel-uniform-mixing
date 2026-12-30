import WheelEvenGrid
import WheelSeedRotate

noncomputable section
namespace WheelEvenSeedLaw
set_option maxHeartbeats 1000000
open scoped BigOperators
open Finset WheelPhaseLaw WheelMeasureLaw WheelOddFamilies WheelSeedRotate WheelEvenGrid WheelLabelLaw WheelEvenMoments WheelHaar
open CyclePilotCharacterWindow
variable {m s:ℕ} [NeZero (2*m)] [NeZero s]

theorem rotate_lag (f:ZMod (2*m)→ZMod (4*s)) (u:ℕ) (hu:u.Coprime (2*m)) (d:ZMod (2*m)) :
    lag (rotate f u) d=lag f ((u:ZMod (2*m))*d) := by
  classical
  let e : ZMod (2*m)≃ZMod (2*m) := Units.mulLeft (ZMod.unitOfCoprime u hu)
  have he (j:ZMod (2*m)) : e j=(u:ZMod (2*m))*j := by simp [e,ZMod.coe_unitOfCoprime]
  have he0 (j:ZMod (2*m)) : e j=0↔j=0 := by
    rw [he]
    have hunit : IsUnit (u:ZMod (2*m)) := (ZMod.isUnit_iff_coprime _ _).mpr hu
    constructor
    · intro h; apply hunit.mul_left_cancel; simpa using h
    · rintro rfl; simp
  unfold lag
  have hh (j:ZMod (2*m)) : (if j=0∨j+d=0 then 0 else WheelOddGridTrace.trace (tag (rotate f u) (j+d)-tag (rotate f u) j)) =
      (if e j=0∨e j+(u:ZMod (2*m))*d=0 then 0 else WheelOddGridTrace.trace (tag f (e j+(u:ZMod (2*m))*d)-tag f (e j))) := by
    have ha : e (j+d)=e j+(u:ZMod (2*m))*d := by simp [he,mul_add]
    rw [← ha]
    simp only [he0]
    simp [WheelEvenGrid.tag,rotate,he,mul_neg,neg_add_rev,mul_add,add_comm]
  simp_rw [hh]
  exact e.sum_comp (fun j:ZMod (2*m)=>if j=0∨j+(u:ZMod (2*m))*d=0 then 0 else WheelOddGridTrace.trace (WheelEvenGrid.tag f (j+(u:ZMod (2*m))*d)-WheelEvenGrid.tag f j))

/-- Any finite legal phase distribution with a strict negative even-lag
margin and zero odd lags yields actual physical mixing; no assumption
on how the finite phase distribution was constructed is made. -/
theorem negative_even {A:Type} [Fintype A] (hn:5≤2*m)
    (hq:sound frequencies (qtag (n:=2*m))) (B:ℝ) (hB:0≤B)
    (z:A→ClockPhase (2*m)) (v:A→ℝ) (hv:∀ k,0≤v k) (hv1:∑ k,v k=1)
    (δ:ℝ) (hδ:0<δ)
    (hmean:∀ d:{d:ZMod (2*m)//d≠0},(∑ k,v k • readout (z k)) d=if d.val.val%2=0 then -(δ:ℂ) else 0) : lateLaw (2*m) B := by
  let a : ℝ := 2/(2+δ)
  let b : ℝ := δ/(2+δ)
  have ha:0<a := by dsimp [a]; positivity
  have hb:0<b := by dsimp [b]; positivity
  have hab:b+a=1 := by dsimp [a,b]; field_simp; ring
  apply WheelCertificate.finite_certificate (by omega) B hB z (fun k=>a*v k) b (fun k=>mul_nonneg ha.le (hv k)) hb
  · rw [← mul_sum,hv1,mul_one,hab]
  · rw [reference_even hn hq]
    simp_rw [mul_smul,← smul_sum]
    funext d
    simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,hmean]
    by_cases hp:d.val.val%2=0 <;> simp [hp,a,b,Complex.ofReal_div,Complex.ofReal_add] <;> field_simp <;> ring

/-- Exact integer negative even-lag certificate, with zero odd-lag
means, gives a physical law by adding a positive Haar reserve. -/
theorem seed_lateLaw {A U:Type} [Fintype A] [Fintype U]
    (hn:5≤2*m) (hq:sound frequencies (qtag (n:=2*m))) (B:ℝ) (hB:0≤B)
    (f:A→ZMod (2*m)→ZMod (4*s)) (u:U→ℕ) (hu:∀ x,(u x).Coprime (2*m))
    (hf:∀ (a:A) (p:ℕ),p.Prime→p∣2*m→∀ j,∑ l:Fin p,f a (j+(l:ℕ) • ((2*m/p:ℕ):ZMod (2*m)))=0)
    (w:A→ℕ) (D:ℕ) (hD:0<D) (hw:∑ a,w a=D) (hU:0<Fintype.card U)
    (hneg:∀ d:ZMod (2*m),d≠0→ ∑ a:A,(w a:ℤ)*∑ x:U,lag (f a) ((u x:ZMod (2*m))*d)=if d.val%2=0 then -(D:ℤ) else 0) : lateLaw (2*m) B := by
  classical
  let K:=A×U×J s
  let z : K→ClockPhase (2*m) := fun k=>atom (by omega) hq (rotate (f k.1) (u k.2.1))
    (rotate_harmonic _ _ (hu k.2.1) (hf k.1)) k.2.2
  let c : ℝ := Fintype.card U
  have hc:0<c := by dsimp [c]; exact_mod_cast hU
  have hspos:0<(s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hDr:0<(D:ℝ) := by exact_mod_cast hD
  let v : K→ℝ := fun k=>(w k.1:ℝ)/D/c*(1/(4*(s:ℝ)))
  have hv:∀ k,0≤v k := fun k=>by dsimp [v]; positivity
  have hjcard : Fintype.card (J s)=4*s := by simp [J,Fintype.card_prod,ZMod.card]; ring
  have hv1 : ∑ k,v k=1 := by
    simp only [K,v,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,hjcard,Nat.cast_mul,Nat.cast_ofNat]
    have hlocal (a:A) : (Fintype.card U:ℝ)*(4*(s:ℝ)*((w a:ℝ)/D/c*(1/(4*(s:ℝ)))))=(w a:ℝ)/D := by
      change c*(4*(s:ℝ)*((w a:ℝ)/D/c*(1/(4*(s:ℝ)))))=_
      field_simp
    simp only [Fintype.card_prod,hjcard,Nat.cast_mul,Nat.cast_ofNat]
    simp_rw [mul_assoc (Fintype.card U:ℝ),hlocal]
    rw [← sum_div]
    exact (div_eq_one_iff_eq hDr.ne').mpr (by exact_mod_cast hw)
  have hmean (d:{d:ZMod (2*m)//d≠0}) : (∑ k,v k • readout (z k)) d = if d.val.val%2=0 then -(1/(c:ℂ)) else 0 := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,Complex.real_smul,readout,K,Fintype.sum_prod_type]
    have he (a:A) (x:U) : ∑ h:J s,(v (a,x,h):ℂ)*lags (z (a,x,h)).val d =
        ((w a:ℝ)/D/c:ℂ)*(lag (f a) ((u x:ZMod (2*m))*d.val):ℂ) := by
      simp only [v,z,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_ofNat,mul_assoc,← mul_sum]
      rw [mul_sum]
      obtain ⟨d,hd⟩ := d
      have hm := mean_lag (m:=m) (s:=s) (by omega) hq (rotate (f a) (u x)) (rotate_harmonic _ _ (hu x) (hf a)) d hd
      rw [hm,rotate_lag _ _ (hu x)]
    have he' (a:A) (x:U) : ∑ h:ZMod (2*s),∑ b:Bool,(v (a,x,(h,b)):ℂ)*lags (z (a,x,(h,b))).val d =
        ((w a:ℝ)/D/c:ℂ)*(lag (f a) ((u x:ZMod (2*m))*d.val):ℂ) := by
      simpa only [J,Fintype.sum_prod_type] using he a x
    simp_rw [he']
    have hh : ∑ a:A,∑ x:U,(((w a:ℝ)/D/c:ℂ)*(lag (f a) ((u x:ZMod (2*m))*d.val):ℂ)) =
        (1/((D:ℂ)*(c:ℂ)))*∑ a:A,(w a:ℂ)*(∑ x:U,(lag (f a) ((u x:ZMod (2*m))*d.val):ℂ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro x _
      push_cast
      ring
    rw [hh]
    have hDC:(D:ℂ)≠0 := by exact_mod_cast hD.ne'
    by_cases hp:d.val.val%2=0
    · have hcert : (∑ a:A,(w a:ℂ)*∑ x:U,(lag (f a) ((u x:ZMod (2*m))*d.val):ℂ))=-(D:ℂ) := by
        exact_mod_cast (by simpa only [hp,if_true] using hneg d.val d.property)
      rw [hcert,if_pos hp]
      field_simp
    · have hcert : (∑ a:A,(w a:ℂ)*∑ x:U,(lag (f a) ((u x:ZMod (2*m))*d.val):ℂ))=0 := by
        exact_mod_cast (by simpa only [hp,if_false] using hneg d.val d.property)
      simp [hp,hcert]
  exact negative_even hn hq B hB z v hv hv1 (1/c) (by positivity) (by
    intro d; simpa only [Complex.ofReal_div,Complex.ofReal_one] using hmean d)

#print axioms negative_even
#print axioms seed_lateLaw
end WheelEvenSeedLaw
