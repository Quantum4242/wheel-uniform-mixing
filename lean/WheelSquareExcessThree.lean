import WheelSquareResidue
import CyclePilotExcessThreeRoot

noncomputable section
namespace WheelSquareExcessThree
open scoped BigOperators
open Finset WheelOddFamilies WheelSquareResidue WheelSquareBudget CyclePilotResidueBlock CyclePilotRadical CyclePilotAxis CyclePilotProjection
open CyclePilotPrimeList CyclePilotTuple CyclePilotFullRootLabel
variable {N s l:ℕ} [NeZero N] [NeZero (3*N)] [NeZero s]
variable {F:Type} [Fintype F] [DecidableEq F] [AddCommGroup F]

theorem square_excess_three [Fintype F] [DecidableEq F]
    (hN : 3≤N) (ho : Odd N) (h3 : 3∣N) (hs:12≤s) (he:s=2*l+2) (hNsz:3*N+1=s^2) (B:ℝ) (hB:0≤B)
    (hm : 1<Fintype.card F) (hmn : 3*Fintype.card F+2*(s-1)≤3*N) (hoF:Odd (Fintype.card F))
    (G : ZMod N→F) (J : ZMod N→F×ZMod 3)
    (href : ∀ a,G (-a)=G a)
    (hGinj : ∀ a c,G a=G c → c=a ∨ c= -a)
    (hJinj : Function.Injective J) (hu : ∀ a,(J a).2≠0)
    (hG : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hJ : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p,J (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    lateLaw (3*N) B := by
  classical
  have hn : 3≤3*N := by omega
  have hon : Odd (3*N) := (by decide : Odd 3).mul ho
  let g : ZMod (3*N) → F×ZMod 3 := residueLabel 1 G (fun a=>(J a).1) (fun a=>(J a).2)
  apply square_from_harmonic hon (by omega) hs he hNsz B hB g
    (residueLabel_reflect 1 (by decide) G _ _ href) _ _ _
    (by rw [Fintype.card_prod,ZMod.card]; omega)
    (by rw [Fintype.card_prod,ZMod.card,mul_comm (Fintype.card F) 3]; exact hmn)
  · intro p hp hd j
    have hd' : p∣N := by
      rcases hp.dvd_mul.mp hd with h|h
      · have hp3 : p=3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
        exact hp3.symm ▸ h3
      · exact h
    apply residueLabel_fibre_zero 1 G _ _ p hd' (hG p hp hd') _ _ j
    · intro a
      simpa only [Prod.fst_sum,Prod.fst_zero] using congrArg Prod.fst (hJ p hp hd' a)
    · intro a
      simpa only [Prod.snd_sum,Prod.snd_zero] using congrArg Prod.snd (hJ p hp hd' a)
  · intro i j _ _ hij hij' h
    rcases residueLabel_three_separates G J href hGinj hJinj hu i j h with he|he
    · exact hij he.symm
    · exact hij' (by rw [he,_root_.neg_neg])
  · rw [Fintype.card_prod,ZMod.card]; exact hoF.mul (by decide)


/-- The coordinate-only certificate lifts through the canonical squarefree axes. -/
theorem square_excess_three_coordinates [Fintype F] [DecidableEq F]
    (hN : 3≤N) (ho : Odd N) (hsq : Squarefree N) (h3 : 3∣N) (hs:12≤s) (he:s=2*l+2) (hNsz:3*N+1=s^2) (B:ℝ) (hB:0≤B)
    (hm : 1<Fintype.card F) (hmn : 3*Fintype.card F+2*(s-1)≤3*N) (hoF:Odd (Fintype.card F))
    (G : (∀ i : PrimeAxis N,ZMod i.val)→F)
    (J : (∀ i : PrimeAxis N,ZMod i.val)→F×ZMod 3)
    (href : ∀ x,G (fun i=> -x i)=G x)
    (hGinj : ∀ x y,G x=G y → y=x ∨ y=(fun i=> -x i))
    (hJinj : Function.Injective J) (hu : ∀ x,(J x).2≠0)
    (hG : ∀ x i,∑ y : ZMod i.val,G (Function.update x i y)=0)
    (hJ : ∀ x i,∑ y : ZMod i.val,J (Function.update x i y)=0) :
    lateLaw (3*N) B := by
  apply square_excess_three hN ho h3 hs he hNsz B hB hm hmn hoF
    (fun a=>G (primeCoordinates a)) (fun a=>J (primeCoordinates a))
  · intro a
    change G (axisPoint primeAxis_dvd (-a))=G (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg,href]
  · intro a c h
    exact axis_label_reflection_injective primeAxis_dvd hsq primeAxis_cover G hGinj a c h
  · exact hJinj.comp (axisPoint_injective_squarefree primeAxis_dvd hsq primeAxis_cover)
  · intro a
    exact hu _
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) G hG i a
  · intro p hp hd a
    obtain ⟨i,hi⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i => Nat.squarefree_iff_prime_squarefree.mp hsq _ (primeAxis_prime i)) J hJ i a

private theorem tuple_odd (ps:List PrimeNat) (hp:∀p∈ps,Odd p.val) :
    Odd (Fintype.card (Tuple ps)) := by
  rw [card_tuple]
  induction ps with
  | nil=>simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hp p (by simp)).mul (ih (fun q h=>hp q (by simp [h])))

theorem square_excess_three_mixed_root
    (hn : 1<N) (ho : Odd N) (hsq : Squarefree N)
    (h3 : 3∣N) (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 7≤p)
    (hs:12≤s) (he:s=2*l+2) (hNsz:3*N+1=s^2) (B:ℝ) (hB:0≤B) :
    lateLaw (3*N) B := by
  classical
  obtain ⟨lo,r,hsplit,hlo,hr,hord,hlt⟩ := ordered_ternary_split ho h3
    (by obtain ⟨p,hp,hd,h7⟩:=hother; exact ⟨p,hp,hd,by omega⟩)
  have hr7 : 7≤r.val := by
    obtain ⟨p,hp,hd,h7⟩ := hother
    have hmem : (⟨p,hp⟩ : PrimeNat)∈orderedPrimes N := (prime_mem N _).mpr hd
    rw [hsplit] at hmem
    rcases List.mem_cons.mp hmem with h|h
    · have hh := congrArg Subtype.val h
      change p=3 at hh
      omega
    · rcases List.mem_append.mp h with h|h
      · have hh := hlt _ h
        change p<r.val at hh
        omega
      · have hh := congrArg Subtype.val (List.mem_singleton.mp h)
        change p=r.val at hh
        omega
  have hc : Fintype.card (Tuple (orderedPrimes N))=N :=
    (card_tuple _).trans (ordered_product N hsq)
  have h : ∃ ps : List PrimeNat, 1<Fintype.card (Tuple ps) ∧
      3*Fintype.card (Tuple ps)+2*(s-1)≤3*N ∧ Odd (Fintype.card (Tuple ps)) ∧
      (∃ G : Tuple (orderedPrimes N)→Tuple ps,
        Harmonic _ G ∧ ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) ∧
      ∃ J : Tuple (orderedPrimes N)→Tuple ps×ZMod 3,
        Harmonic _ J ∧ Function.Injective J ∧ ∀ x,(J x).2≠0 := by
    rw [hsplit] at hc ⊢
    obtain ⟨m0,hm0,hm1,hm2⟩ := CyclePilotStrongBertrand.for_prime r.val r.property hr7
    obtain ⟨m,hm3,hmr,hmlo⟩ := choose_ternary_top r lo hlt ⟨⟨m0,hm0⟩,hm1,hm2⟩
    refine ⟨three::(lo++[m]),tuple_card_last_gt_one (three::lo) m,?_,?_,
      label_ternary_strict_given r m lo hlo hr7 hord hlt hmlo hmr hm3,
      label_ternary_delayed_given r m lo hlo hr7 hord hlt hmlo hmr hm3⟩
    · have hrr : r.val≤s+1 := prime_bound (by omega) hNsz r.property
        (dvd_mul_of_dvd_right ((prime_mem N r).mp
          (hsplit ▸ List.mem_cons_of_mem _ (List.mem_append_right lo (by simp)))) 3)
      have hmo := m.property.odd_of_ne_two (by omega)
      have hro := r.property.odd_of_ne_two (by omega)
      have hgap : m.val+2≤r.val := by obtain ⟨a,ha⟩:=hmo; obtain ⟨b,hb⟩:=hro; omega
      have hc' : N=(3*(lo.map Subtype.val).prod)*r.val := by
        rw [← hc,card_tuple]
        simp only [List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mul_one]
        change 3*((lo.map Subtype.val).prod*r.val)=_
        ring
      have hC : 3*Fintype.card (Tuple (three::(lo++[m])))=(3*(3*(lo.map Subtype.val).prod))*m.val := by
        rw [card_tuple]
        simp only [List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mul_one]
        change 3*(3*((lo.map Subtype.val).prod*m.val))=_
        ring
      rw [hC]
      apply compression_budget (by omega) hNsz hrr _ hgap
      rw [hc']; ring
    · apply tuple_odd
      intro p hp
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|hp|rfl
      · decide
      · exact p.property.odd_of_ne_two (by have := hlo p hp; omega)
      · exact p.property.odd_of_ne_two (by omega)
  obtain ⟨ps,hm,hmn,hoF,⟨G,hG,hGi⟩,J,hJ,hJi,hJu⟩ := h
  let g : Coordinates N→Tuple ps := fun x=>G (packCoordinates x)
  let j : Coordinates N→Tuple ps×ZMod 3 := fun x=>J (packCoordinates x)
  have hinj (x y : Coordinates N) : g x=g y ↔ y=x ∨ y=(fun i=> -x i) :=
    reflect_coordinates G hGi x y
  exact square_excess_three_coordinates (by obtain ⟨k,hk⟩:=ho; omega) ho hsq h3 hs he hNsz B hB hm hmn hoF g j
    (fun x=>(hinj _ _).mpr (Or.inr (by funext i; simp)))
    (fun x y h=>(hinj x y).mp h)
    (hJi.comp (coordinateEquiv (N:=N)).injective) (fun x=>hJu _)
    (harmonic_coordinates G hG) (harmonic_coordinates J hJ)

omit [NeZero (3*N)] in
theorem square_ternary_excess_three
    (hn : 1<N) (ho : Odd N) (h3 : 3∣N) (hM : excess N=3)
    (hother : ∃p : ℕ,Nat.Prime p ∧ p∣N ∧ 7≤p)
    (hs:12≤s) (he:s=2*l+2) (hNsz:N+1=s^2) (B:ℝ) (hB:0≤B) : lateLaw N B := by
  have hprod := excess_mul_radical N
  rw [hM] at hprod
  letI : NeZero (3*radical N) := ⟨hprod.symm ▸ NeZero.ne N⟩
  obtain ⟨p,hp,hd,h7⟩ := hother
  exact (lateLaw_congr hprod B).mp (square_excess_three_mixed_root (radical_gt_one hn)
    (radical_odd ho) (radical_squarefree N) (radical_prime_cover (NeZero.ne N) (by decide) h3)
    ⟨p,hp,radical_prime_cover (NeZero.ne N) hp hd,h7⟩ hs he (by rwa [hprod]) B hB)



#print axioms square_excess_three
#print axioms square_excess_three_mixed_root
#print axioms square_ternary_excess_three
end WheelSquareExcessThree
