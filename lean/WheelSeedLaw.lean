import WheelSeedRotate

noncomputable section
namespace WheelSeedLaw
set_option maxHeartbeats 1000000
open scoped BigOperators
open Finset WheelPhaseLaw WheelMeasureLaw WheelOddConstruct WheelOddFamilies WheelSeedReadout WheelSeedRotate
variable {n s:ℕ} [NeZero n] [NeZero s]

/-- A rational certificate on base root labels and rim unit permutations
is sufficient for actual physical UAM. All finite verification is
integer arithmetic in the signed lag table; the analytic transfer is
the same strict-margin theorem used for the infinite families. -/
theorem seed_lateLaw {A U:Type} [Fintype A] [Fintype U]
    (ho:Odd n) (hn:9≤n) (hs:q n=(s:ℝ)) (B:ℝ) (hB:0≤B)
    (f:A→ZMod n→ZMod (4*s)) (u:U→ℕ)
    (hu:∀ x,(u x).Coprime n)
    (h0:∀ x,f x 0=1)
    (hf:∀ (x:A) (p:ℕ),p.Prime→p∣n→∀ j,∑ l:Fin p,f x (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0)
    (w:A→ℕ) (D:ℕ) (hD:0<D) (hw:∑ a,w a=D) (hU:0<Fintype.card U)
    (hneg:∀ d:ZMod n,d≠0→
      ∑ a:A,(w a:ℤ)*∑ x:U,lagInt (f a) ((u x:ZMod n)*d)=-(D:ℤ)) : lateLaw n B := by
  classical
  let J:=A×U×ZMod (2*s)
  let z : J→ClockPhase n := fun k=>atom (by omega) hs (rotate (f k.1) (u k.2.1))
    (rotate_zero _ _ (h0 k.1)) (rotate_harmonic _ _ (hu k.2.1) (hf k.1)) k.2.2
  let c : ℝ := Fintype.card U
  have hc:0<c := by dsimp [c]; exact_mod_cast hU
  have hspos:0<(s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hDr:0<(D:ℝ) := by exact_mod_cast hD
  let v : J→ℝ := fun k=>(w k.1:ℝ)/D/c*(1/(2*(s:ℝ)))
  have hv:∀ k,0≤v k := by intro k; dsimp [v]; positivity
  have hv1 : ∑ k,v k=1 := by
    simp only [J,v,Fintype.sum_prod_type,sum_const,ZMod.card,card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hlocal (a:A) :
       (Fintype.card U:ℝ)*(Fintype.card (ZMod (2*s)):ℝ)*((w a:ℝ)/D/c*(1/(2*(s:ℝ))))=(w a:ℝ)/D := by
      rw [ZMod.card]
      push_cast
      change c*(2*(s:ℝ))*((w a:ℝ)/D/c*(1/(2*(s:ℝ))))=_
      field_simp
    -- Expose the two constant finite sums before canceling their sizes.
    have hlocal' (a:A) :
       (Fintype.card U:ℝ)*((Fintype.card (ZMod (2*s)):ℝ)*((w a:ℝ)/D/c*(1/(2*(s:ℝ)))))=(w a:ℝ)/D := by
      rw [← mul_assoc,hlocal]
    simp_rw [Fintype.card_prod,Nat.cast_mul,hlocal]
    rw [← sum_div]
    exact (div_eq_one_iff_eq hDr.ne').mpr (by exact_mod_cast hw)
  let δ : ℝ := 1/(c*s)
  have hδ:0<δ := by dsimp [δ]; positivity
  apply negative_margin ho hn B hB z v hv hv1 δ hδ
  funext d
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,Complex.real_smul,readout,J,Fintype.sum_prod_type]
  have he (a:A) (x:U) :
      ∑ h:ZMod (2*s),(v (a,x,h):ℂ)*lags (z (a,x,h)).val d =
      ((w a:ℝ)/D/c:ℂ)*((lagInt (f a) ((u x:ZMod n)*d.val):ℂ)/(s:ℂ)) := by
    simp only [v,z,atom,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_ofNat,mul_assoc,← mul_sum]
    rw [mul_sum,mean_lag hs _ (rotate_zero _ _ (h0 a)) d.val d.property,lagInt_rotate _ _ (hu x)]
  simp_rw [he]
  have hsC:(s:ℂ)≠0 := by exact_mod_cast NeZero.ne s
  have hDC:(D:ℂ)≠0 := by exact_mod_cast hD.ne'
  have hcC:(c:ℂ)≠0 := by exact_mod_cast hc.ne'
  have hh : ∑ a:A,∑ x:U,(((w a:ℝ)/D/c:ℂ)*((lagInt (f a) ((u x:ZMod n)*d.val):ℂ)/(s:ℂ))) =
      (1/((D:ℂ)*(c:ℂ)*(s:ℂ)))*∑ a:A,(w a:ℂ)*(∑ x:U,(lagInt (f a) ((u x:ZMod n)*d.val):ℂ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro x _
    push_cast
    ring
  rw [hh]
  have hcert : (∑ a:A,(w a:ℂ)*∑ x:U,(lagInt (f a) ((u x:ZMod n)*d.val):ℂ))=-(D:ℂ) := by
    exact_mod_cast hneg d.val d.property
  rw [hcert]
  simp [δ,Complex.ofReal_div]
  field_simp

#print axioms seed_lateLaw
end WheelSeedLaw
