import WheelSectorPhaseLaw
import WheelSectorBudget

noncomputable section
namespace WheelSectorCriterion
set_option maxHeartbeats 2000000
open scoped BigOperators
open Finset WheelPhaseLaw WheelMeasureLaw WheelOddReference WheelOddFamilies WheelLabelLaw WheelCycleLift WheelSectorPhaseLaw WheelEvenSectorMoments WheelEvenSeedLaw WheelSectorBudget CyclePilotCorrelatedCategories
open CyclePilotCharacterWindow CyclePilotCorrelation CyclePilotEvenGapCount
variable {m:ℕ} [NeZero (2*m)] {A B:Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B] [AddCommGroup B]

/-- The finite-group input to both even-sector wheel families. The
input is a genuine sound full-rim spectral tag, not a cycle mixing claim. -/
structure SectorPack {n:ℕ} [NeZero n] where
  f : ZMod n→A×B
  one : A×B
  a : ZMod n
  ha : a≠0
  han : a≠ -a
  hap : a.val%2=(-a).val%2
  hhalf : (2:ℤ) • one=f 0
  hinj : Function.Injective (fun x:A×B=>(2:ℤ) • x)
  hs : sound lam f
  href : ∀ i,f (-i)=f i
  hEven : ∀ i,i.val%2=0→(f i).2=0
  hOdd : ∀ i,i.val%2≠0→(f i).1=0
  hzero : ∀ i,f i=0↔i=a∨i= -a
  hsep : ∀ i j,i.val%2=j.val%2→lam i≠lam j→f i≠f j

variable (S:SectorPack (n:=2*m) (A:=A) (B:=B))

private theorem f0ne : S.f 0≠0 := by
  intro h
  rcases (S.hzero 0).mp h with h|h
  · exact S.ha h.symm
  · exact S.ha (by simpa using h.symm)
private theorem f0snd : (S.f 0).2=0 := S.hEven 0 (by simp)
private theorem even_coh (c d:ℝ) (i j:ZMod (2*m)) (hpar:i.val%2=j.val%2) (hne:lam i≠lam j) :
    coherence c d (S.f i-S.f j)=c := by
  have h := sub_ne_zero.mpr (S.hsep i j hpar hne)
  by_cases hi:i.val%2=0
  · have hj:j.val%2=0 := hpar.symm.trans hi
    have hf:(S.f i-S.f j).2=0 := by simp [S.hEven i hi,S.hEven j hj]
    have hg:(S.f i-S.f j).1≠0 := by intro h0; apply h; exact Prod.ext h0 hf
    simp only [coherence,hf,hg,if_true,if_false]
  · have hj:j.val%2≠0 := fun hz=>hi (hpar.trans hz)
    have hf:(S.f i-S.f j).1=0 := by simp [S.hOdd i hi,S.hOdd j hj]
    have hg:(S.f i-S.f j).2≠0 := by intro h0; apply h; exact Prod.ext hf h0
    simp only [coherence,hf,hg,if_true,if_false]
private theorem opposite_coh (c d:ℝ) (i j:ZMod (2*m)) (hpar:i.val%2≠j.val%2) :
    coherence c d (S.f i-S.f j)=if i=S.a∨i= -S.a∨j=S.a∨j= -S.a then c else d := by
  have hne : ¬(S.f i=0∧S.f j=0) := by
    rintro ⟨h1,h2⟩
    apply hpar
    rcases (S.hzero i).mp h1 with h1|h1 <;> rcases (S.hzero j).mp h2 with h2|h2 <;> rw [h1,h2] <;> simp [S.hap]
  have he : (i=S.a∨i= -S.a∨j=S.a∨j= -S.a) ↔ S.f i=0∨S.f j=0 := by rw [S.hzero,S.hzero]; tauto
  by_cases hi:i.val%2=0
  · have hj:j.val%2≠0 := fun hz=>hpar (hi.trans hz.symm)
    have h1 := S.hEven i hi; have h2 := S.hOdd j hj
    have h3 : (S.f i).1=0↔S.f i=0 := ⟨fun h=>Prod.ext h h1,fun h=>congrArg Prod.fst h⟩
    have h4 : (S.f j).2=0↔S.f j=0 := ⟨fun h=>Prod.ext h2 h,fun h=>congrArg Prod.snd h⟩
    by_cases hz:S.f i=0 <;> by_cases hw:S.f j=0 <;> simp [coherence,h1,h2,h3,h4,he,hz,hw] at hne ⊢
  · have hj:j.val%2=0 := by
      have h1:=Nat.mod_lt i.val (by decide:0<2); have h2:=Nat.mod_lt j.val (by decide:0<2); omega
    have h1 := S.hOdd i hi; have h2 := S.hEven j hj
    have h3 : (S.f i).2=0↔S.f i=0 := ⟨fun h=>Prod.ext h1 h,fun h=>congrArg Prod.snd h⟩
    have h4 : (S.f j).1=0↔S.f j=0 := ⟨fun h=>Prod.ext h h2,fun h=>congrArg Prod.fst h⟩
    by_cases hz:S.f i=0 <;> by_cases hw:S.f j=0 <;> simp [coherence,h1,h2,h3,h4,he,hz,hw] at hne ⊢

private theorem hub_coh_odd_zero (c d:ℝ) (ha:S.a.val%2≠0) (j:ZMod (2*m)) (hj:j≠0) :
    coherence c d (S.f j-S.f 0)-coherence c d (S.f j)=
      if j.val%2=0 then 0 else if j=S.a∨j= -S.a then c-1 else d-c := by
  have h0 := f0ne S; have h0s := f0snd S
  have h0f:(S.f 0).1≠0 := fun h=>h0 (Prod.ext h h0s)
  by_cases hp:j.val%2=0
  · have hne : S.f j≠0 := by
      intro h
      rcases (S.hzero j).mp h with h|h <;> rw [h] at hp
      · exact ha hp
      · exact ha (S.hap.trans hp)
    have hjs:=S.hEven j hp
    have hjf:(S.f j).1≠0 := fun h=>hne (Prod.ext h hjs)
    have hh : lam j≠lam (0:ZMod (2*m)) := by
      intro h; rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h <;> exact hj (by simpa using h)
    rw [even_coh S c d j 0 (by simpa using hp) hh]
    simp [coherence,hjs,hjf,hp]
  · have hjf:=S.hOdd j hp
    by_cases hz:S.f j=0
    · simp [coherence,hz,h0s,h0f,hp,(S.hzero j).mp hz]
    · have hjs:(S.f j).2≠0 := fun h=>hz (Prod.ext hjf h)
      have hzz:¬(j=S.a∨j= -S.a) := fun h=>hz ((S.hzero j).mpr h)
      simp [coherence,h0s,h0f,hjf,hjs,hp,hzz]

/-- Generic physical law from strict moment parameters and a sound
sector pack. Both families differ only by the parity of the two zero tags. -/
theorem from_parameters (hn:5≤2*m) (hA:1<Fintype.card A) (hB:1<Fintype.card B)
    (hq:sound frequencies (qtag (n:=2*m))) (B0:ℝ) (hB0:0≤B0)
    (c d x:ℝ) (hx:0≤x) (hsmall:x*q (2*m)≤1)
    (hP:∀ s t,0<mass (Fintype.card A) (Fintype.card B) c d s t)
    (hneg:2+((2*m:ℕ)-4:ℝ)*c<0)
    (hfair:S.a.val%2=0→x=0 ∧ 4*c+((2*m:ℕ)-6:ℝ)*d=0)
    (hbias:S.a.val%2≠0→4*c+((2*m:ℕ)-6:ℝ)*d+x*(d-c)=0 ∧ 2*c+((2*m:ℕ)-4:ℝ)*d+x*(c-1)=0) : lateLaw (2*m) B0 := by
  classical
  let g := liftTag S.f S.one
  have hg : sound frequencies g := lift_sound S.f S.one S.hhalf S.hinj S.hs hq
  have hg0:g (.inl ())=0 := rfl
  let z : K A B→ClockPhase (2*m) := atomP g hg hq hg0
  let P := mass (Fintype.card A) (Fintype.card B) c d
  let v : K A B→ℝ := weight g P x
  have hqpos:0<q (2*m) := by unfold q; positivity
  have hv : ∀ k,0≤v k := fun k=>weight_nonneg hA hB g P (fun s t=>(hP s t).le) x hx hqpos.le hsmall k
  have hv1 : ∑ k,v k=1 := weight_mass hA hB g P (mass_sum _ _ _ _) x
  let M (i j:ZMod (2*m)) : ℂ := ∑ k,(v k:ℂ)*coefficients (z k).val i*starRingEnd ℂ (coefficients (z k).val j)
  have hmom (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) : M i j=(coherence c d (S.f i-S.f j):ℂ) := by
    simpa [M,v,z,P,g,liftTag,r,hi,hj] using moment_nonzero hA hB g hg hq hg0 c d x i j hi hj
  have heq (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i=lam j) : M i j=1 := by
    rw [hmom i j hi hj]
    rcases (CyclePilotOddGapCount.lam_eq_iff _ _).mp h with h|h
    · rw [h,sub_self]; simp [coherence]
    · rw [h,S.href,sub_self]; simp [coherence]
  have hne (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (h:lam i≠lam j) (hp:i.val%2=j.val%2) : M i j=(c:ℂ) := by rw [hmom i j hi hj,even_coh S c d i j hp h]
  have hcross (i j:ZMod (2*m)) (hi:i≠0) (hj:j≠0) (hp:i.val%2≠j.val%2) : M i j=if i=S.a∨i= -S.a∨j=S.a∨j= -S.a then (c:ℂ) else d := by
    rw [hmom i j hi hj,opposite_coh S c d i j hp]
    split_ifs <;> rfl
  have hhub (j:ZMod (2*m)) (hj:j≠0) : M j 0+M 0 (-j)=(x:ℂ)*((coherence c d (S.f j-S.f 0):ℂ)-(coherence c d (S.f j):ℂ)) := by
    unfold M
    rw [← sum_add_distrib]
    simp_rw [mul_assoc,← mul_add]
    have h := moment_hub hA hB g hg hq hg0 c d x j hj (by simp [g,liftTag,p,r]) (by simp [g,liftTag,r,hj,S.href]) hqpos.ne'
    have hhalf : (2:ℕ) • S.one=S.f 0 := by simpa only [two_zsmul,two_nsmul] using S.hhalf
    simpa [v,z,P,g,liftTag,r,p,hj,hhalf] using h
  apply negative_even hn hq B0 hB0 z v hv hv1 (-(2+((2*m:ℕ)-4:ℝ)*c)) (by linarith)
  intro l
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,Complex.real_smul,readout,lags,WheelFourier.corr,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc]
  change (∑ j,M (j+l.val) j)=_
  by_cases hl:l.val.val%2=0
  · rw [even_lag M c heq hne l.val l.property hl,if_pos hl,add_assoc,hhub _ l.property]
    have hh : (x:ℂ)*((coherence c d (S.f l.val-S.f 0):ℂ)-(coherence c d (S.f l.val):ℂ))=0 := by
      by_cases ha:S.a.val%2=0
      · simp [(hfair ha).1]
      · have h:=hub_coh_odd_zero S c d ha l.val l.property
        rw [if_pos hl] at h
        norm_cast
        rw [h,mul_zero]
    rw [hh,add_zero]; push_cast; ring
  · rw [odd_lag M (c:ℂ) (d:ℂ) S.a S.ha S.han S.hap hcross l.val l.property hl,if_neg hl,add_assoc,hhub _ l.property]
    by_cases ha:S.a.val%2=0
    · have hno:¬(l.val=S.a∨l.val= -S.a) := by
        rintro (h|h) <;> apply hl <;> rw [h] <;> simp [ha,← S.hap]
      rw [if_neg hno,(hfair ha).1]
      simp only [zero_mul,add_zero,Complex.ofReal_zero]
      push_cast
      exact_mod_cast (hfair ha).2
    · have hh:=hub_coh_odd_zero S c d ha l.val l.property
      rw [if_neg hl] at hh
      by_cases h:l.val=S.a∨l.val= -S.a
      · rw [if_pos h] at hh ⊢
        rw [← Complex.ofReal_sub,hh]
        push_cast
        exact_mod_cast (hbias ha).2
      · rw [if_neg h] at hh ⊢
        rw [← Complex.ofReal_sub,hh]
        push_cast
        exact_mod_cast (hbias ha).1

/-- One compact sufficient criterion for both nonsquare even families.
The only graph-specific work left is providing the sector pack and size
budget. Strict margin ensures a Haar reserve without biasing Haar itself. -/
theorem from_pack (hm:4≤m) (hmBias:S.a.val%2≠0→14≤m)
    (hA:1<Fintype.card A) (hB:1<Fintype.card B)
    (hAb:Fintype.card A<m-2) (hBb:Fintype.card B<m-2)
    (hns:¬IsSquare (2*m+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw (2*m) B0 := by
  let T : ℝ := (m:ℝ)-2
  have hmR : (4:ℝ)≤m := by exact_mod_cast hm
  have hT:1<T := by dsimp [T]; linarith
  have hTr:0<T := by linarith
  have hAr : (1:ℝ)<Fintype.card A := by exact_mod_cast hA
  have hBr : (1:ℝ)<Fintype.card B := by exact_mod_cast hB
  have hAbR : (Fintype.card A:ℝ)<T := by
    have hh : ((Fintype.card A:ℕ):ℝ)+2<(m:ℝ) := by exact_mod_cast (by omega : Fintype.card A+2<m)
    dsimp [T]; linarith
  have hBbR : (Fintype.card B:ℝ)<T := by
    have hh : ((Fintype.card B:ℕ):ℝ)+2<(m:ℝ) := by exact_mod_cast (by omega : Fintype.card B+2<m)
    dsimp [T]; linarith
  have h4 : ((2*m:ℕ)-4:ℝ)=2*T := by push_cast; dsimp [T]; ring
  have h6 : ((2*m:ℕ)-6:ℝ)=2*T-2 := by push_cast; dsimp [T]; ring
  have hq := WheelClockArithmetic.clock_sound hns
  by_cases ha:S.a.val%2=0
  · obtain ⟨c,d,hc,he,hP⟩ := fair_budget T _ _ hT hAr hBr hAbR hBbR
    have hneg : 2+((2*m:ℕ)-4:ℝ)*c<0 := by
      rw [h4]
      have hh:=mul_lt_mul_of_pos_left hc (show 0<2*T by positivity)
      have ht : T≠0 := hTr.ne'
      field_simp at hh
      nlinarith
    apply from_parameters S (by omega) hA hB hq B0 hB0 c d 0 (by norm_num) (by simp) hP hneg
    · intro _; exact ⟨rfl,by rw [h6]; exact he⟩
    · intro h; exact False.elim (h ha)
  · have hT12:12≤T := by
      have hh:(14:ℝ)≤m := by exact_mod_cast (hmBias ha)
      dsimp [T]; linarith
    obtain ⟨c,d,x,hc,hx,hs,hI,hJ,hP⟩ := biased_budget T _ _ hT12 hAr hBr hAbR hBbR
    have hneg : 2+((2*m:ℕ)-4:ℝ)*c<0 := by
      rw [h4]
      have hh:=mul_lt_mul_of_pos_left hc (show 0<2*T by positivity)
      have ht : T≠0 := hTr.ne'
      field_simp at hh
      nlinarith
    have hqs : q (2*m)^2=2*T+5 := by unfold q; rw [Real.sq_sqrt (by positivity)]; push_cast; dsimp [T]; ring
    have hq0 : 0≤q (2*m) := Real.sqrt_nonneg _
    have hsmall:x*q (2*m)≤1 := by
      have hh : (x*q (2*m))^2<1 := by rw [mul_pow,hqs,mul_comm]; exact hs
      nlinarith
    apply from_parameters S (by omega) hA hB hq B0 hB0 c d x hx.le hsmall hP hneg
    · intro h; exact False.elim (ha h)
    · intro _; rw [h4,h6]; exact ⟨hI,hJ⟩

theorem from_pack_order {n:ℕ} [NeZero n] {m:ℕ} (hn:n=2*m)
    (S:SectorPack (n:=n) (A:=A) (B:=B)) (hm:4≤m) (hmBias:S.a.val%2≠0→14≤m)
    (hA:1<Fintype.card A) (hB:1<Fintype.card B) (hAb:Fintype.card A<m-2) (hBb:Fintype.card B<m-2)
    (hns:¬IsSquare (n+1)) (B0:ℝ) (hB0:0≤B0) : lateLaw n B0 := by
  subst n
  exact from_pack S hm hmBias hA hB hAb hBb hns B0 hB0

#print axioms from_pack
#print axioms from_parameters
end WheelSectorCriterion
