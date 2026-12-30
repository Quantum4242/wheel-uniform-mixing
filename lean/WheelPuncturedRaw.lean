import WheelPuncturedTwirl

noncomputable section
namespace WheelPuncturedRaw
open scoped BigOperators ComplexConjugate
open Finset CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl
open CyclePilotPhaseCriterion CyclePilotCorrelation
variable {N:ℕ} [NeZero N]

structure Raw (N:ℕ) [NeZero N] (J:Type) [Fintype J] (μ:ℝ) (D S:ZMod N→ℂ) where
  weight : J→ℝ
  phase : J→ZMod N→Circle
  nonneg : ∀ a,0≤weight a
  mass : ∑ a,weight a=μ
  legal : ∀ a,CyclePilotPhaseCriterion.legal lam (phase a)
  reflect : ∀ a j,phase a (-j)=phase a j
  diff : ∀ h,∑ a,(weight a:ℂ)*WheelPuncturedLaw.D (phase a) h=D h
  sum : ∀ h,∑ a,(weight a:ℂ)*WheelPuncturedLaw.S (phase a) h=S h

def finish {J:Type} [Fintype J] {δ:ℝ} {D S:ZMod N→ℂ}
    (L:Raw N J 1 D S) (hd:∀ h≠0,D h=-(δ:ℂ)) (hs:∀ h,S h=0) :
    WheelPuncturedLaw.Law N J δ where
  weight:=L.weight
  phase:=L.phase
  nonneg:=L.nonneg
  mass:=L.mass
  legal:=L.legal
  reflect:=L.reflect
  difference:=fun h hh=>(L.diff h).trans (hd h hh)
  anomalous:=fun h=>(L.sum h).trans (hs h)

def gather {I:Type} [Fintype I] {J:I→Type} [∀ i,Fintype (J i)]
    {μ:I→ℝ} {D S:I→ZMod N→ℂ} (L:∀ i,Raw N (J i) (μ i) (D i) (S i)) :
    Raw N (Sigma J) (∑ i,μ i) (fun h=>∑ i,D i h) (fun h=>∑ i,S i h) where
  weight:=fun a=>(L a.1).weight a.2
  phase:=fun a=>(L a.1).phase a.2
  nonneg:=fun a=>(L a.1).nonneg a.2
  mass:=by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    exact (L i).mass
  legal:=fun a=>(L a.1).legal a.2
  reflect:=fun a=>(L a.1).reflect a.2
  diff:=by intro h; rw [Fintype.sum_sigma]; simp_rw [Raw.diff]
  sum:=by intro h; rw [Fintype.sum_sigma]; simp_rw [Raw.sum]

variable {Q:ℕ} [NeZero Q] {J C:Type} [Fintype J] [Fintype C] [Nonempty C]

theorem twirl_mass_general (W:J→ℤ) (L:ℤ) (hL:0<L) :
    ∑ a:TwirlIndex N J C,twirlWeight W L a=((∑ a,W a:ℤ):ℝ)/L := by
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hU : (0:ℝ)<Fintype.card (UnitIndex N) := by exact_mod_cast Fintype.card_pos
  have hC : (0:ℝ)<Fintype.card C := by exact_mod_cast Fintype.card_pos
  simp only [Fintype.sum_prod_type,twirlWeight,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  rw [show (∑ a : J,(Fintype.card (UnitIndex N):ℝ)*(Fintype.card C:ℝ)*
      ((W a:ℝ)/((L:ℝ)*Fintype.card (UnitIndex N)*Fintype.card C))) =
      ∑ a,(W a:ℝ)/(L:ℝ) by
    apply sum_congr rfl
    intro a ha
    field_simp]
  rw [←sum_div]
  push_cast
  rfl

def fromTwirl (hn:1<N) (ho:Odd N)
    (s:C→ZMod Q) (t:J→ZMod N→ZMod Q) (W:J→ℤ) (L scale:ℤ) (hL:0<L) (hscale:0<scale)
    (KD KS:ZMod Q→ZMod Q→ℤ)
    (hKD:∀ x y,∑ c,ZMod.stdAddChar (s c*(x-y))=(Fintype.card C:ℂ)*(KD x y:ℂ)/(scale:ℂ))
    (hKS:∀ x y,∑ c,ZMod.stdAddChar (s c*(x+y))=(Fintype.card C:ℂ)*(KS x y:ℂ)/(scale:ℂ))
    (hs:∀ a j,t a (-j)=t a j)
    (hf:∀ a p,p.Prime→p∣N→∀ j,∑ l:Fin p,t a (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hW:∀ a,0≤W a) :
    Raw N (TwirlIndex N J C) (((∑ a,W a:ℤ):ℝ)/L)
      (fun h=>(orbitSum (weightedPunct KD t W) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ)))
      (fun h=>(orbitSum (weightedPunct KS t W) h:ℂ)/((L:ℂ)*Fintype.card (UnitIndex N)*(scale:ℂ))) where
  weight:=twirlWeight W L
  phase:=twirlPhase s t
  nonneg:=twirl_weight_nonneg W L hL hW
  mass:=twirl_mass_general W L hL
  legal:=twirl_legal hn ho s t hs hf
  reflect:=twirl_reflect s t hs
  diff:=punctDiff s t W L scale hL hscale KD hKD
  sum:=punctSum s t W L scale hL hscale KS hKS

#print axioms gather
#print axioms fromTwirl
#print axioms finish
end WheelPuncturedRaw
