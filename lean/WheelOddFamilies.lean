import WheelClockArithmetic
import CyclePilotAllOddSquarefree
import CyclePilotCanonicalRadicalLift

noncomputable section
namespace WheelOddFamilies
open scoped BigOperators
open Finset CyclePilotCharacterWindow CyclePilotCorrelation WheelPhaseLaw WheelLabelLaw WheelCycleLift
open CyclePilotProjection CyclePilotAxis CyclePilotRadical CyclePilotResidueBlock
open CyclePilotPrimeList CyclePilotTuple CyclePilotFullRootLabel

/-- Statement of the complete physical finite mixing law with an arbitrary
waiting-time lower bound. The integer n counts rim vertices. -/
def lateLaw (n:ℕ) [NeZero n] (B:ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (t w:J→ℝ), Fintype.card J≤n/2+1 ∧
    Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
    ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
      (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ)

theorem lateLaw_congr {n m:ℕ} [NeZero n] [NeZero m] (h:n=m) (B:ℝ) :
    lateLaw n B ↔ lateLaw m B := by subst m; rfl

/-- One shared bridge from harmonic root labels to an actual late wheel law. -/
theorem from_harmonic {n:ℕ} [NeZero n] {F:Type} [Fintype F] [DecidableEq F] [AddCommGroup F]
    (ho:Odd n) (hn:9≤n) (hns:¬IsSquare (n+1)) (B:ℝ) (hB:0≤B)
    (f:ZMod n→F) (hs:∀ j,f (-j)=f j)
    (hf:∀ p:ℕ,Nat.Prime p→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0)
    (hsep:∀ i j:ZMod n,i≠0→j≠0→i≠j→i≠ -j→f i≠f j)
    (hoF:Odd (Fintype.card F)) (hm:1<Fintype.card F) (hmn:Fintype.card F<n-2) :
    lateLaw n B := by
  have hf' : sound lam f := by
    intro v hv
    apply real_relation_all_orders (by omega : 1<n) v f _ hs hf
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero ho j hj)
    · simp only [freq] at hv
      simp only [eigenvalue_real]
      exact_mod_cast hv
  obtain ⟨one,hone⟩ := odd_card_half hoF (f 0)
  exact odd_wheel_from_cycle_labels ho hn B hB f one hone (odd_card_double hoF)
    hf' (WheelClockArithmetic.clock_sound hns) hsep hm hmn

section PuncturedDecoder
variable {M N L:ℕ} [NeZero M] [NeZero N] [NeZero L] [NeZero (M*N)]
variable {F:Type} [AddCommGroup F]
theorem lowLabel_separates_nonzero (b : ℕ) (hL : b<L)
    (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (hG : ∀ a c, a≠0 → c≠0 → G a=G c → c=a ∨ c= -a)
    (hH : Function.Injective H) (hu : ∀ a, IsUnit (v a))
    (r s : Fin M) (a c : ZMod N) (hr : r.val≤b) (ht : s.val≤b)
    (ha : blockEquiv M N (r,a)≠0) (hc : blockEquiv M N (s,c)≠0)
    (he : lowLabel G H v r a=lowLabel G H v s c) :
    blockEquiv M N (s,c)=blockEquiv M N (r,a) ∨
      blockEquiv M N (s,c)= -blockEquiv M N (r,a) := by
  by_cases hr0 : r.val=0 <;> by_cases hs0 : s.val=0
  · have hh := congrArg Prod.fst he
    simp [lowLabel,hr0,hs0] at hh
    have hsr : s=r := Fin.ext (hs0.trans hr0.symm)
    subst s
    have ha' : a≠0 := by intro h; subst a; exact ha (by simp [blockEquiv_apply,hr0,embed_zero])
    have hc' : c≠0 := by intro h; subst c; exact hc (by simp [blockEquiv_apply,hr0,embed_zero])
    rcases hG a c ha' hc' hh with h|h
    · subst c; exact Or.inl rfl
    · right
      subst c
      rw [blockEquiv_apply,blockEquiv_apply]
      simp [hr0,embed_neg]
  · exact False.elim (lowLabel_nonzero b hL G H v hu s c hs0 ht (by
      rw [← he]
      simp [lowLabel,hr0]))
  · exact False.elim (lowLabel_nonzero b hL G H v hu r a hr0 hr (by
      rw [he]
      simp [lowLabel,hs0]))
  · have hh := congrArg Prod.fst he
    simp [lowLabel,hr0,hs0] at hh
    have hac := hH hh
    subst c
    have hh' := congrArg Prod.snd he
    simp [lowLabel,hr0,hs0] at hh'
    have hh'' : (r.val:ZMod L)=(s.val:ZMod L) := (hu a).mul_right_cancel hh'
    have hval := congrArg ZMod.val hh''
    rw [ZMod.val_natCast_of_lt (by omega : r.val<L),ZMod.val_natCast_of_lt (by omega : s.val<L)] at hval
    have hrs : r=s := Fin.ext hval
    subst s
    exact Or.inl rfl

theorem residueLabel_separates_nonzero (b : ℕ) (hM : M=2*b+1) (hL : b<L)
    (G H : ZMod N → F) (v : ZMod N → ZMod L)
    (hs : ∀ a, G (-a)=G a) (hG : ∀ a c, a≠0 → c≠0 → G a=G c → c=a ∨ c= -a)
    (hH : Function.Injective H) (hu : ∀ a, IsUnit (v a))
    (x y : ZMod (M*N)) (hx0:x≠0) (hy0:y≠0) (he : residueLabel b G H v x=residueLabel b G H v y) :
    y=x ∨ y= -x := by
  obtain ⟨r,a,hr,hx,hxr⟩ := residueLabel_canonical b hM G H v hs x
  obtain ⟨s,c,ht,hy,hys⟩ := residueLabel_canonical b hM G H v hs y
  have ha : blockEquiv M N (r,a)≠0 := hx.elim (fun h=>h ▸ hx0) (fun h=>h ▸ (neg_ne_zero.mpr hx0))
  have hc : blockEquiv M N (s,c)≠0 := hy.elim (fun h=>h ▸ hy0) (fun h=>h ▸ (neg_ne_zero.mpr hy0))
  have hh := lowLabel_separates_nonzero b hL G H v hG hH hu r s a c hr ht ha hc (hxr.symm.trans (he.trans hys))
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hh with hh|hh <;>
    rw [hx,hy] at hh
  all_goals first | exact Or.inl hh | exact Or.inr hh |
    exact Or.inl (neg_injective hh) | exact Or.inr (neg_injective (by simpa using hh)) |
    exact Or.inl (by simpa using congrArg Neg.neg hh) |
    exact Or.inr (by simpa using congrArg Neg.neg hh) | simp_all

end PuncturedDecoder

/-- Direct reuse of the canonical residue-label construction. No
reimplementation of the old prime-fibre harmonicity proof. -/
theorem residue_lateLaw {M N:ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
    {F:Type} [Fintype F] [DecidableEq F] [AddCommGroup F]
    (hN:1<N) (hoN:Odd N) (hoM:Odd M) (hM5:5≤M) (hsq:Squarefree N)
    (hns:¬IsSquare (M*N+1)) (B:ℝ) (hB:0≤B)
    (hcard:Fintype.card F=N)
    (hcover:∀ p:ℕ,Nat.Prime p→p∣M*N→p∣N)
    (G H:ZMod N→F) (hs:∀ a,G (-a)=G a)
    (hGinj:∀ a c,a≠0→c≠0→G a=G c→c=a∨c= -a) (hHinj:Function.Injective H)
    (hG:∀ p:ℕ,Nat.Prime p→p∣N→∀ a,∑ l:Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH:∀ p:ℕ,Nat.Prime p→p∣N→∀ a,∑ l:Fin p,H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    lateLaw (M*N) B := by
  classical
  obtain ⟨b,hb⟩ := hoM
  have hM : M=2*b+1 := by omega
  obtain ⟨L,hoL,hbL,hLM⟩ := exists_auxiliary_modulus M b hM hM5
  letI : NeZero L := ⟨by omega⟩
  let v : ZMod N→ZMod L := fun a=>(rootIntegerMask a:ℤ)
  have hu (a:ZMod N) : IsUnit (v a) :=
    signed_power_two_unit hoL _ (rootIntegerMask_signed hoN a)
  have hv (p:ℕ) (hp:Nat.Prime p) (hd:p∣N) (a:ZMod N) :
      ∑ l:Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    have h := congrArg (fun x:ℤ=>(x:ZMod L)) (rootIntegerMask_fibre_zero hsq p hp hd a)
    simpa only [v,Int.cast_sum,Int.cast_zero] using h
  let f : ZMod (M*N)→F×ZMod L := residueLabel b G H v
  have hF : Fintype.card (F×ZMod L)=N*L := by simp [hcard]
  have hmin : 3≤N := by obtain ⟨k,hk⟩ := hoN; omega
  have hbudget : Fintype.card (F×ZMod L)<M*N-2 := by
    rw [hF]
    have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hLM)
    rw [Nat.mul_succ,mul_comm N M] at hh
    omega
  have hp : 9≤M*N := by nlinarith
  apply from_harmonic ((show Odd M from ⟨b,by omega⟩).mul hoN) hp hns B hB f
    (residueLabel_reflect b hM G H v hs) _ _ _ _ hbudget
  · intro p hp hd j
    have hd' := hcover p hp hd
    exact residueLabel_fibre_zero b G H v p hd' (hG p hp hd') (hH p hp hd') (hv p hp hd') j
  · intro i j hi hj hij hij' he
    rcases residueLabel_separates_nonzero b hM hbL G H v hs hGinj hHinj hu i j hi hj he with h|h
    · exact hij h.symm
    · exact hij' (by rw [h,_root_.neg_neg])
  · rw [hF]; exact hoN.mul hoL
  · rw [hF]; have : 0<L := Nat.pos_of_ne_zero (NeZero.ne L); nlinarith

theorem radical_coordinate_lateLaw {n:ℕ} [NeZero n]
    (hn:1<n) (ho:Odd n) (hM:5≤excess n)
    (hns:¬IsSquare (n+1)) (B:ℝ) (hB:0≤B)
    (G:Coordinates (radical n)→Coordinates (radical n))
    (hs:∀ x,G (fun i=> -x i)=G x)
    (hi:∀ x y,G x=G y→y=x∨y=(fun i=> -x i))
    (hG:∀ x i,∑ y:ZMod i.val,G (Function.update x i y)=0) : lateLaw n B := by
  classical
  letI : NeZero (excess n) := ⟨by omega⟩
  letI : NeZero (excess n*radical n) := ⟨by rw [excess_mul_radical]; exact NeZero.ne n⟩
  have hc (p:ℕ) (hp:Nat.Prime p) (hd:p∣excess n*radical n) : p∣radical n := by
    rw [excess_mul_radical] at hd
    exact radical_prime_cover (NeZero.ne n) hp hd
  apply (lateLaw_congr (excess_mul_radical n) B).mp
  apply residue_lateLaw (radical_gt_one hn) (radical_odd ho) (excess_odd ho) hM
    (radical_squarefree n) (by rwa [excess_mul_radical]) B hB
    (coordinates_card (radical_squarefree n)) hc (fun a=>G (primeCoordinates a)) actualH
    _ _ (actualH_injective (radical_odd ho) (radical_squarefree n)) _
    (actualH_fibre_zero (radical_odd ho) (radical_squarefree n))
  · intro a
    change G (axisPoint primeAxis_dvd (-a))=G (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg,hs]
  · intro a c _ _ h
    exact axis_label_reflection_injective primeAxis_dvd (radical_squarefree n) primeAxis_cover G hi a c h
  · intro p hp hd a
    obtain ⟨i,hi'⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp (radical_squarefree n) _ (primeAxis_prime i))
      G hG i a

theorem all_large_excess {n:ℕ} [NeZero n]
    (hn:1<n) (ho:Odd n) (hM:5≤excess n) (hns:¬IsSquare (n+1))
    (hmin:∀ p:ℕ,Nat.Prime p→p∣n→5≤p) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨G,hs,hi,hG⟩ := same_coordinate_label (N:=radical n) (radical_gt_one hn)
    (fun p hp hd=>hmin p hp (hd.trans (radical_dvd n)))
  exact radical_coordinate_lateLaw hn ho hM hns B hB G hs hi hG

theorem ternary_excess {n:ℕ} [NeZero n]
    (hn:1<n) (ho:Odd n) (hM:5≤excess n) (hns:¬IsSquare (n+1))
    (h3:3∣n) (hother:∃p:ℕ,Nat.Prime p∧p∣n∧5≤p) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨p,hp,hpd,hp5⟩ := hother
  have h3r := radical_prime_cover (NeZero.ne n) (by decide : Nat.Prime 3) h3
  have hpr := radical_prime_cover (NeZero.ne n) hp hpd
  obtain ⟨G,hs,hi,hG⟩ := same_ternary_coordinate_label (N:=radical n)
    (radical_odd ho) h3r ⟨p,hp,hpr,hp5⟩
  exact radical_coordinate_lateLaw hn ho hM hns B hB G hs hi hG

private theorem tuple_odd (ps:List PrimeNat) (hp:∀p∈ps,Odd p.val) :
    Odd (Fintype.card (Tuple ps)) := by
  rw [card_tuple]
  induction ps with
  | nil=>simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hp p (by simp)).mul (ih (fun q h=>hp q (by simp [h])))

theorem ternary_squarefree {n:ℕ} [NeZero n] (hn:9≤n) (ho:Odd n) (hsq:Squarefree n)
    (hns:¬IsSquare (n+1)) (h3:3∣n) (hother:∃p:ℕ,Nat.Prime p∧p∣n∧5≤p)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  obtain ⟨lo,r,he,hlo,hr,hord,hlt⟩ := ordered_ternary_split ho h3 hother
  have hr7 : 7≤r.val := by
    by_contra! hr7
    have hr5 : r.val=5 := by
      have hp := r.property
      have he : r.val=5∨r.val=6 := by omega
      rcases he with h|h
      · exact h
      · rw [h] at hp; exact False.elim ((by decide:¬Nat.Prime 6) hp)
    have hlo0 : lo=[] := by
      cases lo with
      | nil=>rfl
      | cons p ps=>
        have h := hlo p (List.mem_cons_self ..)
        have h' := hlt p (List.mem_cons_self ..)
        omega
    have hN := ordered_product n hsq
    rw [he,hlo0] at hN
    change 3*(r.val*1)=n at hN
    rw [hr5] at hN
    have hn15 : n=15 := by omega
    exact hns ⟨4,by omega⟩
  obtain ⟨a,ha,ha1,ha2⟩ := CyclePilotStrongBertrand.for_prime r.val r.property hr7
  obtain ⟨m,hm1,hmr,hmlo⟩ := choose_ternary_top r lo hlt ⟨⟨a,ha⟩,ha1,ha2⟩
  obtain ⟨G,hG,hi⟩ := label_ternary_strict_given r m lo hlo hr7 hord hlt hmlo hmr hm1
  have hm : Fintype.card (Tuple (three::(lo++[m]))) < Fintype.card (Tuple (three::(lo++[r]))) := by
    simp only [card_tuple,List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mul_one]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hmr (tuple_length_positive lo)) (by decide)
  let F := Tuple (three::(lo++[m]))
  have hc : Fintype.card (Tuple (orderedPrimes n))=n := (card_tuple _).trans (ordered_product n hsq)
  have hmN : Fintype.card F<n := by rw [he] at hc; exact hc ▸ hm
  have hD : 3 ∣ Fintype.card F := by
    rw [card_tuple]; change 3 ∣ 3*((lo++[m]).map Subtype.val).prod
    exact dvd_mul_right _ _
  have hbudget : Fintype.card F<n-2 := by
    obtain ⟨a,ha⟩ := hD
    obtain ⟨b,hb⟩ := h3
    omega
  have hm' : 1<Fintype.card F := by
    change 1<Fintype.card (Tuple ((three::lo)++[m]))
    exact tuple_card_last_gt_one (three::lo) m
  have hoddF : Odd (Fintype.card F) := by
    apply tuple_odd
    intro p hp
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|hp|rfl
    · decide
    · exact p.property.odd_of_ne_two (by have := hlo p hp; omega)
    · exact p.property.odd_of_ne_two (by omega)
  have hpack : ∃ G' : Tuple (orderedPrimes n)→F,Harmonic _ G' ∧
      ∀ x y,G' x=G' y↔x=y∨x=neg _ y := by
    rw [he]; exact ⟨G,hG,hi⟩
  obtain ⟨G',hG',hi'⟩ := hpack
  let g : Coordinates n→F := fun x=>G' (packCoordinates x)
  have hinj (x y:Coordinates n) : g x=g y↔y=x∨y=(fun i=> -x i) := reflect_coordinates G' hi' x y
  exact odd_squarefree_from_axes ho hn hsq B hB g
    (fun x=>(hinj _ _).mpr (Or.inr (by funext i; simp))) (harmonic_coordinates G' hG')
    (fun x y h=>(hinj x y).mp h) hoddF hm' hbudget (WheelClockArithmetic.clock_sound hns)

private theorem nonzero_three : ∀ a c : ZMod 3, a≠0 → c≠0 → c=a ∨ c= -a := by decide

/-- R=3 has only one nonzero reflection pair. The deleted zero mode
allows a constant central tag, eliminating the old ternary obstruction. -/
theorem pure_ternary_excess {n:ℕ} [NeZero n]
    (ho:Odd n) (hr:radical n=3) (hM:5≤excess n)
    (hns:¬IsSquare (n+1)) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  let M := excess n
  have hprod : M*3=n := by simpa [M,hr] using excess_mul_radical n
  letI : NeZero M := ⟨by dsimp [M]; omega⟩
  letI : NeZero (M*3) := ⟨hprod.symm ▸ NeZero.ne n⟩
  apply (lateLaw_congr hprod B).mp
  apply residue_lateLaw (N:=3) (F:=ZMod 3) (by decide) (by decide)
    (excess_odd ho) hM (Nat.prime_three.prime.squarefree) (by rwa [hprod]) B hB (by simp)
    _ (fun _=>0) id (by simp) _ Function.injective_id _ _
  · intro p hp hd
    rw [hprod] at hd
    simpa [hr] using radical_prime_cover (NeZero.ne n) hp hd
  · intro a c ha hc _
    exact nonzero_three a c ha hc
  · simp
  · intro p hp hd a
    have he : p=3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd
    subst p
    fin_cases a <;> decide

#print axioms pure_ternary_excess
#print axioms from_harmonic
#print axioms residue_lateLaw
#print axioms radical_coordinate_lateLaw
#print axioms all_large_excess
#print axioms ternary_excess
#print axioms ternary_squarefree
end WheelOddFamilies

