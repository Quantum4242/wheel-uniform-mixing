import WheelClock
import WheelEvenSectorMoments

noncomputable section
namespace WheelSectorBudget
open scoped BigOperators Topology
open Finset CyclePilotCorrelatedCategories Filter

/-- Strict negative even-lag margin for 8-divisible rims. This avoids
retargeting a positive density after a clock constraint is imposed. -/
theorem fair_budget (T E O:ℝ) (hT:1<T) (hE:1<E) (hO:1<O) (hET:E<T) (hOT:O<T) :
    ∃ c d:ℝ,c< -1/T ∧ 4*c+(2*T-2)*d=0 ∧ ∀ s t:Bool,0<mass E O c d s t := by
  let c0 := -1/T
  let d := fun c:ℝ=> -2*c/(T-1)
  have hd0 : d c0=2/(T*(T-1)) := by
    dsimp [d,c0]
    field_simp [show T≠0 by linarith,show T-1≠0 by linarith] <;> ring
  have hpos (s t:Bool) : 0<mass E O c0 (d c0) s t := by
    rw [hd0]
    have h := parity_mass_margin (T+1) E O (by linarith) hE hO (by linarith) (by linarith) s t
    simpa only [show T+1-1=T by ring,show T+1-2=T-1 by ring] using h
  have hcont (s t:Bool) : Continuous (fun c:ℝ=>mass E O c (d c) s t) := by
    cases s <;> cases t <;> simp only [mass,joint,marginal,d] <;> fun_prop
  have hnear (s t:Bool) : ∀ᶠ c in 𝓝 c0,0<mass E O c (d c) s t := continuousAt_const.eventually_lt (hcont s t).continuousAt (hpos s t)
  have hnear' : ∀ᶠ c in 𝓝 c0,∀ s t:Bool,0<mass E O c (d c) s t := by
    filter_upwards [hnear false false,hnear false true,hnear true false,hnear true true] with c h1 h2 h3 h4 s t
    cases s <;> cases t <;> assumption
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hnear'
  let c := c0-ε/2
  have hmem : dist c c0<ε := by
    rw [Real.dist_eq]
    dsimp [c]
    rw [show c0-ε/2-c0= -(ε/2) by ring,abs_neg,abs_of_nonneg (by positivity)]
    linarith
  refine ⟨c,d c,by dsimp [c,c0]; linarith,?_,hball hmem⟩
  dsimp [d]
  field_simp
  ring

/-- Parametrize the biased two-sector cancellation by the tilt x,
then perturb x upwards. Both odd-lag equations stay IDENTICALLY zero,
while the even-lag moment becomes strictly negative. -/
def denom (T x:ℝ) := x^2+4*T*x-4*(T+1)
def cfun (T x:ℝ) := x*(2*T-2+x)/denom T x
def dfun (T x:ℝ) := -cfun T x*(4-x)/(2*T-2+x)

theorem bias_identities (T x:ℝ) (hD:denom T x≠0) (hN:2*T-2+x≠0) :
    4*cfun T x+(2*T-2)*dfun T x+x*(dfun T x-cfun T x)=0 ∧
    2*cfun T x+2*T*dfun T x+x*(cfun T x-1)=0 := by
  constructor <;> simp only [dfun,cfun] <;> field_simp [hD,hN] <;> unfold denom <;> ring_nf <;> field_simp [show -2+x+T*2≠0 by convert hN using 1 <;> ring] <;> ring

theorem biased_budget (T E O:ℝ) (ht:12≤T) (hE:1<E) (hO:1<O) (hET:E<T) (hOT:O<T) :
    ∃ c d x:ℝ,c< -1/T ∧ 0<x ∧ (2*T+5)*x^2<1 ∧
      4*c+(2*T-2)*d+x*(d-c)=0 ∧ 2*c+2*T*d+x*(c-1)=0 ∧
      ∀ s t:Bool,0<mass E O c d s t := by
  let x0 := Real.sqrt (T^2+4)-T
  have hT:0<T := by linarith
  have h0 : 0<x0 := by
    dsimp [x0]
    nlinarith [Real.sq_sqrt (show 0≤T^2+4 by positivity), Real.sqrt_nonneg (T^2+4)]
  have hquad : x0^2+2*T*x0=4 := by dsimp [x0]; nlinarith [Real.sq_sqrt (show 0≤T^2+4 by positivity)]
  have hTx : T*x0<2 := by nlinarith [sq_pos_of_pos h0]
  have hd0 : denom T x0<0 := by unfold denom; nlinarith
  have hn0 : 0<2*T-2+x0 := by linarith
  have hc0 : cfun T x0= -1/T := by
    unfold cfun
    field_simp [hd0.ne,hT.ne']
    unfold denom
    linear_combination (T+1)*hquad
  have hsmall : (2*T+5)*x0^2<1 := by
    have h1:4*(2*T+5)<T^2 := by nlinarith
    have h2:(T*x0)^2<4 := by nlinarith [mul_pos hT h0]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg T)
    nlinarith [mul_lt_mul_of_pos_left h2 (show 0<2*T+5 by positivity)]
  have hid := bias_identities T x0 hd0.ne hn0.ne'
  have hdform : dfun T x0=(2+(T+1)*x0)/(2*T^2) := by
    have hh := hid.2
    rw [hc0] at hh
    field_simp [hT.ne'] at hh ⊢
    nlinarith
  have hlo : (-1/T)^2<dfun T x0 := by rw [hdform]; field_simp; nlinarith
  have hhi : dfun T x0<2/(T*(T-1)) := by
    rw [hdform]
    have hT1 : 0<T-1 := by linarith
    apply (div_lt_div_iff₀ (by positivity : 0<2*T^2) (by positivity : 0<T*(T-1))).mpr
    have h := mul_lt_mul_of_pos_right hTx hT1
    nlinarith [mul_lt_mul_of_pos_left hTx hT, mul_lt_mul_of_pos_left h hT]
  have hpos (s t:Bool) : 0<mass E O (cfun T x0) (dfun T x0) s t := by
    rw [hc0]
    exact WheelClock.interpolated_mass ht hE hO hET hOT hlo hhi s t
  have hdenC : Continuous (denom T) := by unfold denom; fun_prop
  have hcC : ContinuousAt (cfun T) x0 := by
    unfold cfun
    have hn : Continuous (fun x:ℝ=>x*(2*T-2+x)) := by fun_prop
    exact hn.continuousAt.div hdenC.continuousAt hd0.ne
  have hdC : ContinuousAt (dfun T) x0 := by
    unfold dfun
    have h1 : Continuous (fun x:ℝ=>4-x) := by fun_prop
    have h2 : Continuous (fun x:ℝ=>2*T-2+x) := by fun_prop
    exact (hcC.neg.mul h1.continuousAt).div h2.continuousAt hn0.ne'
  have hmC (s t:Bool) : ContinuousAt (fun x=>mass E O (cfun T x) (dfun T x) s t) x0 := by
    cases s <;> cases t <;> simp only [mass,joint,marginal] <;> fun_prop
  have hnd : ∀ᶠ x in 𝓝 x0,denom T x<0 := hdenC.continuousAt.eventually_lt continuousAt_const hd0
  have hnC : Continuous (fun x:ℝ=>2*T-2+x) := by fun_prop
  have hnn : ∀ᶠ x in 𝓝 x0,0<2*T-2+x := continuousAt_const.eventually_lt hnC.continuousAt hn0
  have hsC : Continuous (fun x:ℝ=>(2*T+5)*x^2) := by fun_prop
  have hsn : ∀ᶠ x in 𝓝 x0,(2*T+5)*x^2<1 := hsC.continuousAt.eventually_lt continuousAt_const hsmall
  have hmn (s t:Bool) : ∀ᶠ x in 𝓝 x0,0<mass E O (cfun T x) (dfun T x) s t := continuousAt_const.eventually_lt (hmC s t) (hpos s t)
  have hnear : ∀ᶠ x in 𝓝 x0,denom T x<0 ∧ 0<2*T-2+x ∧ (2*T+5)*x^2<1 ∧ ∀ s t:Bool,0<mass E O (cfun T x) (dfun T x) s t := by
    filter_upwards [hnd,hnn,hsn,hmn false false,hmn false true,hmn true false,hmn true true] with x h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1,h2,h3,?_⟩
    intro s t; cases s <;> cases t <;> assumption
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let x := x0+ε/2
  have hx : x0<x := by dsimp [x]; linarith
  have hmem : dist x x0<ε := by
    rw [Real.dist_eq]
    dsimp [x]
    rw [show x0+ε/2-x0=ε/2 by ring,abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨hxD,hxN,hxs,hxm⟩ := hball hmem
  have hx0:0<x := lt_trans h0 hx
  have hcx : cfun T x< -1/T := by
    unfold cfun
    apply (div_lt_iff_of_neg hxD).mpr
    have he : x*(2*T-2+x)-(-1/T)*denom T x=(T+1)/T*(x^2+2*T*x-4) := by
      unfold denom; field_simp; ring
    have hp : 0<x^2+2*T*x-4 := by nlinarith [mul_pos (sub_pos.mpr hx) (add_pos hx0 h0),mul_pos hT (sub_pos.mpr hx)]
    have H := mul_pos (by positivity : 0<(T+1)/T) hp
    rw [← he] at H
    exact sub_pos.mp H
  obtain ⟨hI,hJ⟩ := bias_identities T x hxD.ne hxN.ne'
  exact ⟨cfun T x,dfun T x,x,hcx,hx0,hxs,hI,hJ,hxm⟩

#print axioms fair_budget
#print axioms biased_budget
end WheelSectorBudget
