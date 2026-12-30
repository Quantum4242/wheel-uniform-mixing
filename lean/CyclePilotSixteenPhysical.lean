import CyclePilotSixteenLift
import CyclePilotSixteenTernary
import CyclePilotSixteenFive
import CyclePilotCompactEightfoldPhysical

noncomputable section
namespace CyclePilotSixteenLift
open scoped BigOperators
open Finset CyclePilotSixteenMixed CyclePilotTuple CyclePilotAxis CyclePilotFullRootLabel
open CyclePilotPrimeList CyclePilotRadical CyclePilotProductCharacters AddChar
open CyclePilotDyadicMixedPhysical
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {N M : ℕ} [NeZero N] [NeZero M] [NeZero (M*N)]

def tupleRoot (hoN : Odd N) (hsq : Squarefree N) (B : Basic (orderedPrimes N)) :
    Root N (Tuple (orderedPrimes N)) := by
  classical
  let f : ZMod N→Tuple (orderedPrimes N) := fun x=>packCoordinates (primeCoordinates x)
  have hfi : Function.Injective f :=
    (coordinateEquiv (N:=N)).injective.comp (axisPoint_injective_squarefree primeAxis_dvd hsq (primeAxis_cover (N:=N)))
  have hfr (x : ZMod N) : f (-x)=CyclePilotTuple.neg _ (f x) := by
    change packCoordinates (axisPoint primeAxis_dvd (-x))=_
    rw [axisPoint_neg,pack_coordinate_neg]
    rfl
  have hfib {A : Type} [AddCommGroup A] (g : Tuple (orderedPrimes N)→A) (hg : Harmonic _ g)
      (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
      ∑ l : Fin p,g (f (a+(l:ℕ) • ((N/p:ℕ):ZMod N)))=0 := by
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i))
      (fun x=>g (packCoordinates x)) (harmonic_coordinates g hg) i a
  refine {
    G:=B.G∘f,H:=B.H∘f,c:=B.c∘f,d:=B.d∘f,
    Gref:=fun x=>by simp only [Function.comp_apply,hfr,B.Gref],
    Href:=fun x=>by simp only [Function.comp_apply,hfr,B.Href],
    cref:=fun x=>by simp only [Function.comp_apply,hfr,B.cref],
    dref:=fun x=>by simp only [Function.comp_apply,hfr,B.dref],
    Hinj:=B.Hinj.comp hfi, cn:=fun x=>B.cn _,dn:=fun x=>B.dn _,
    Geq:=?_,Gopp:=fun x y h=>B.Gopp _ _ h,GH:=fun x y h=>B.GH _ _ h,
    H0:=?_, Gf:=hfib _ B.Gh,Hf:=hfib _ B.Hh,cf:=hfib _ B.ch,df:=hfib _ B.dh
  }
  · intro x y h hc
    rcases B.Geq _ _ h hc with he|he
    · left; exact hfi he
    · right; exact hfi (he.trans (hfr y).symm)
  · apply tuple_no_two_torsion
    · intro p hp
      exact odd_prime_divisor_ge_three hoN p ((prime_mem N p).mp hp)
    · have h := B.Href (f 0)
      rw [← hfr 0,_root_.neg_zero] at h
      exact h

theorem finiteUniform_sixteen_tuple (hN : 3≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (B : Basic (orderedPrimes N)) : residueLaw (16*(M*N)) := by
  classical
  let F := Tuple (orderedPrimes N)
  let χ := tupleChar (orderedPrimes N)
  let χ7 := cyclicChar 7
  let χM := cyclicChar M
  let ch := prodChar (prodChar χ χ7) χM
  have hs := prodChar_sym χ χ7 (tupleChar_sym _) (cyclicChar_sym 7)
  have hp := prodChar_sep χ χ7 (tupleChar_sym _) (cyclicChar_sym 7)
    (tupleChar_sep _) (cyclicChar_sep 7)
  have hchSym := prodChar_sym (prodChar χ χ7) χM hs (cyclicChar_sym M)
  have hchSep := prodChar_sep (prodChar χ χ7) χM hs (cyclicChar_sym M) hp (cyclicChar_sep M)
  have hFc : Fintype.card F=N := (card_tuple (orderedPrimes N)).trans (ordered_product N hsq)
  have hc : Fintype.card ((F×ZMod 7)×ZMod M)=7*N*M := by
    simp only [Fintype.card_prod,ZMod.card,hFc]
    ring
  have hm0 : 0<M := NeZero.pos M
  have hm : 3≤M*N := hN.trans (Nat.le_mul_of_pos_left N hm0)
  have h1 : 1<Fintype.card ((F×ZMod 7)×ZMod M) := by rw [hc]; nlinarith
  have h2 : Fintype.card ((F×ZMod 7)×ZMod M)<4*2^1*(M*N)-1 := by
    rw [hc]
    have hh : 7*N*M+M*N=8*(M*N) := by ring
    norm_num
    omega
  exact finiteUniform_packed (a:=1) (m₀:=M*N) (hoM.mul hoN)
    (CyclePilotSixteenLift.pack (lift (tupleRoot hoN hsq B) hoN hsq hoM hcover))
    ch ch hchSym hchSym hchSep hchSep ⟨h1,h2⟩ ⟨h1,h2⟩

theorem basic_exists (hoN : Odd N)
    (hlarge : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p) :
    Nonempty (Basic (orderedPrimes N)) := by
  obtain ⟨q,hq,hqd,hq5⟩ := hlarge
  let Q : PrimeNat := ⟨q,hq⟩
  have hQ : Q∈orderedPrimes N := (prime_mem N Q).mpr hqd
  by_cases h3 : 3∣N
  · obtain ⟨lo,r,he,hlo,hr,horder,hlt⟩ := ordered_ternary_split hoN h3 ⟨q,hq,hqd,by omega⟩
    have hr5 : 5≤r.val := by
      rw [he] at hQ
      rcases List.mem_cons.mp hQ with h|h
      · have hh := congrArg Subtype.val h
        change q=3 at hh
        omega
      · rcases List.mem_append.mp h with hh|hh
        · have ht := hlt Q hh
          change q<r.val at ht
          omega
        · simp only [List.mem_singleton] at hh
          have hv := congrArg Subtype.val hh
          change q=r.val at hv
          omega
    obtain ⟨B⟩ := ordinary_list_five_or_more r lo hr5 hlo horder hlt
    rw [he]
    apply ternary _ _ B
    intro p hp
    rcases List.mem_append.mp hp with hh|hh
    · exact hlo p hh
    · simp only [List.mem_singleton] at hh; subst p; omega
  · have hall (p : PrimeNat) (hp : p∈orderedPrimes N) : 5≤p.val := by
      have hd := (prime_mem N p).mp hp
      have ht := odd_prime_divisor_ge_three hoN p hd
      by_contra! h
      have h4 : p.val=3 ∨ p.val=4 := by omega
      rcases h4 with h4|h4
      · exact h3 (h4 ▸ hd)
      · have hh := p.property
        rw [h4] at hh
        exact (by decide : ¬Nat.Prime 4) hh
    rcases List.eq_nil_or_concat' (orderedPrimes N) with he|⟨lo,r,he⟩
    · rw [he] at hQ; simp at hQ
    · have hord := ordered_pairwise N
      rw [he,List.pairwise_append] at hord
      have hlt (p : PrimeNat) (hp : p∈lo) := hord.2.2 p hp r (by simp)
      have hr5 : 5≤r.val := by
        rw [he] at hQ
        rcases List.mem_append.mp hQ with h|h
        · have ht := hlt Q h
          change q<r.val at ht
          omega
        · simp only [List.mem_singleton] at h
          have hv := congrArg Subtype.val h
          change q=r.val at hv
          omega
      obtain ⟨B⟩ := ordinary_list_five_or_more r lo hr5 (fun p hp=>hall p (he.symm ▸ List.mem_append_left [r] hp)) hord.1 hlt
      rw [he]
      exact ⟨B.basic⟩

theorem finiteUniform_sixteen_large_prime {m : ℕ} [NeZero m] [NeZero (16*m)]
    (ho : Odd m) (hlarge : ∃p : ℕ,Nat.Prime p ∧ p∣m ∧ 5≤p) : residueLaw (16*m) := by
  obtain ⟨p,hp,hpd,hp5⟩ := hlarge
  have hprod := excess_mul_radical m
  letI : NeZero (radical m) := ⟨by intro h; rw [h,mul_zero] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  letI : NeZero (16*(excess m*radical m)) := ⟨by rw [hprod]; exact NeZero.ne (16*m)⟩
  have hpr := radical_prime_cover (NeZero.ne m) hp hpd
  have hN : 3≤radical m := by have := Nat.le_of_dvd (NeZero.pos (radical m)) hpr; omega
  have hcover (p : ℕ) (hp : Nat.Prime p) (hd : p∣excess m*radical m) : p∣radical m := by
    rw [hprod] at hd
    exact radical_prime_cover (NeZero.ne m) hp hd
  obtain ⟨B⟩ := basic_exists (N:=radical m) (radical_odd ho) ⟨p,hp,hpr,hp5⟩
  exact residueLaw_congr (congrArg (fun n : ℕ=>16*n) hprod)
    (finiteUniform_sixteen_tuple (M:=excess m) hN (radical_odd ho) (radical_squarefree m)
      (excess_odd ho) hcover B)

#print axioms basic_exists
#print axioms finiteUniform_sixteen_large_prime
#print axioms tupleRoot
#print axioms finiteUniform_sixteen_tuple
end CyclePilotSixteenLift
