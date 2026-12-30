import WheelSquareSeedBuckets

noncomputable section
namespace WheelSquareSeedOrbit
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate CyclePilotOrbit WheelSeedReadout
open WheelSquareSeedBuckets WheelSquareEvenSeedLaw WheelOddFamilies
variable {m s:ℕ} [NeZero (2*m)] [NeZero s]

def G (D:ℕ) (d:ZMod (2*m)) : ℤ :=
    if d=0 then (Fintype.card (UnitIndex (2*m)):ℤ)*(D:ℤ)*(1+(s:ℤ)*((2*m:ℕ)-1:ℕ))
    else if 2∣d.val.gcd (2*m) then -(D:ℤ) else 0

theorem G_unit (D:ℕ) (u:UnitIndex (2*m)) (d:ZMod (2*m)) :
    G (s:=s) D ((u:ZMod (2*m))*d)=G (s:=s) D d := by
  have hz : (u:ZMod (2*m))*d=0↔d=0 := by
    constructor
    · intro h; exact u.isUnit.mul_left_cancel (by simpa using h)
    · rintro rfl; simp
  unfold G
  simp only [gcd_eq_of_unit_mul,hz]

theorem aggregate_weightedLag {A:Type} [Fintype A] (v:ℕ) [NeZero v] (hv:v∣(2*m))
    (f:A→ZMod (2*m)→ZMod (4*s)) (w:A→ℕ) :
    aggregate v (fun d=>∑ a,(w a:ℤ)*lagInt (f a) d)=∑ a,(w a:ℤ)*fastLag v (f a) := by
  simp_rw [fastLag_eq v hv]
  unfold aggregate
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp_all

theorem seed_from_aggregates {A:Type} [Fintype A]
    (hn:9≤2*m) (hs:WheelPhaseLaw.q (2*m)=(s:ℝ)) (B:ℝ) (hB:0≤B)
    (f:A→ZMod (2*m)→ZMod (4*s))
    (h0:∀ x,f x 0=1)
    (hf:∀ (x:A) (p:ℕ),p.Prime→p∣(2*m)→∀ j,∑ l:Fin p,f x (j+(l:ℕ) • (((2*m)/p:ℕ):ZMod (2*m)))=0)
    (w:A→ℕ) (D:ℕ) (hD:0<D) (hw:∑ a,w a=D)
    (hcert:∀ v∈(2*m).divisors,
      (Fintype.card (UnitIndex (2*m)):ℤ)*aggregate v (fun d=>∑ a,(w a:ℤ)*lagInt (f a) d)=
        aggregate v (G (m:=m) (s:=s) D)) : lateLaw (2*m) B := by
  let U:=UnitIndex (2*m)
  let u:U→ℕ := fun x=>(x:ZMod (2*m)).val
  have hu (x:U) : (u x).Coprime (2*m) := ZMod.val_coe_unit_coprime x
  have hU : 0<Fintype.card U := Fintype.card_pos
  apply seed_lateLaw hn hs B hB f u hu h0 hf w D hD hw hU
  intro d hd
  let F:ZMod (2*m)→ℤ := fun x=> (Fintype.card U:ℤ)*∑ a,(w a:ℤ)*lagInt (f a) x
  have hagg (v:ℕ) (hv:v∈(2*m).divisors) : aggregate v F=aggregate v (G (m:=m) (s:=s) D) := by
    unfold F
    rw [aggregate_mul]
    exact hcert v hv
  have he := orbit_target F (G (s:=s) D) (G_unit (m:=m) (s:=s) D) hagg d
  have he' : orbitSum F d=(Fintype.card U:ℤ)*∑ a,(w a:ℤ)*∑ x:U,lagInt (f a) ((u x:ZMod (2*m))*d) := by
    unfold orbitSum F
    rw [←mul_sum,sum_comm]
    simp_rw [←mul_sum,u,ZMod.natCast_zmod_val]
    rfl
  rw [he'] at he
  have hcard : (Fintype.card U:ℤ)≠0 := by exact_mod_cast hU.ne'
  have hh := mul_left_cancel₀ hcard he
  have hpar : 2∣d.val.gcd (2*m)↔d.val%2=0 := by
    rw [Nat.dvd_gcd_iff]
    simp [Nat.dvd_iff_mod_eq_zero]
  simpa only [G,hd,if_false,hpar] using hh

#print axioms seed_from_aggregates
end WheelSquareSeedOrbit
