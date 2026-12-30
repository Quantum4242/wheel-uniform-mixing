import WheelPuncturedBuckets

noncomputable section
namespace WheelPuncturedSixthRaw
open scoped BigOperators
open Finset CyclePilotCoreMargin CyclePilotCorePacked CyclePilotPackedOdd CyclePilotSixthCertificate
open WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate WheelPuncturedBuckets
variable {N:ℕ} [NeZero N] {J:Type} [Fintype J]

/-- Pure sixth-root seed verifier, with only packed residue buckets.
The test supplies no analytic theorem assumptions. -/
def certify (hn:1<N) (ho:Odd N) (width:ℕ) (data:J→ℕ) (W:J→ℤ)
    (L:ℤ) (hL:0<L) (hW:∀ a,0≤W a) (hmass:∑ a,W a=L)
    (hf:∀ a p,p.Prime→p∣N→∀ j,∑ l:Fin p,label (N:=N) (M:=6) width (data a)
        (j+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hD:∀ v∈N.divisors,20*rawPunct6D N v width data W=2*aggregate v (target (N:=N) L 2 1 20))
    (hS:∀ v∈N.divisors,rawPunct6S N v width data W=0) :
    WheelPuncturedLaw.Law N (TwirlIndex N J (Fin 2)) (1/20) := by
  let t : J→ZMod N→ZMod 6 := fun a=>label width (data a)
  let FD := weightedPunct diff6 t W
  let FS := weightedPunct sum6 t W
  have hd : ∀ x y,∑ c:Fin 2,ZMod.stdAddChar (signs6 c*(x-y))=
    (Fintype.card (Fin 2):ℂ)*(diff6 x y:ℂ)/(2:ℂ) := by
    intro x y; rw [signs6_spec,diff6]; norm_num
  have hs : ∀ x y,∑ c:Fin 2,ZMod.stdAddChar (signs6 c*(x+y))=
    (Fintype.card (Fin 2):ℂ)*(sum6 x y:ℂ)/(2:ℂ) := by
    intro x y; rw [signs6_spec,sum6]; norm_num
  have hrefl : ∀ a j,t a (-j)=t a j := by intro a j; simp [t,label,distance_reflect]
  have R := fromTwirl hn ho signs6 t W L 2 hL (by decide) diff6 sum6 hd hs hrefl hf hW
  have hmass' : ((∑ a,W a:ℤ):ℝ)/L=1 := by
    rw [hmass,div_self]
    exact_mod_cast hL.ne'
  rw [hmass'] at R
  apply finish R
  · intro h hh
    have hagg (v:ℕ) (hv:v∈N.divisors) :
        aggregate v (fun h=>20*total (fun _:Fin 1=>FD) (fun _=>1) h)=aggregate v (target (N:=N) L 2 1 20) := by
      have he := hD v hv
      rw [rawPunct6D_eq v hv] at he
      simp only [aggregate_mul,total,Fin.sum_univ_one,one_mul]
      change 20*aggregate v FD=_
      exact by linarith [he]
    have E:=allDiff (fun _:Fin 1=>FD) (fun _=>1) (fun _=>2) L 2 1 20 hL
      (by decide) (by decide) (by simp) (by simp) hagg h hh
    simpa [FD,Complex.ofReal_div] using E
  · intro h
    have hagg (v:ℕ) (hv:v∈N.divisors) :
        aggregate v (total (fun _:Fin 1=>FS) (fun _=>1))=0 := by
      have he := hS v hv
      rw [rawPunct6S_eq v hv] at he
      rw [show total (fun _:Fin 1=>FS) (fun _=>1)=FS from funext (fun x=>by simp [total])]
      change aggregate v FS=0
      exact by linarith [he]
    have E:=allSum (fun _:Fin 1=>FS) (fun _=>1) (fun _=>2) L 2 hL
      (by decide) (by simp) (by simp) hagg h
    simpa [FS] using E

#print axioms certify
end WheelPuncturedSixthRaw
