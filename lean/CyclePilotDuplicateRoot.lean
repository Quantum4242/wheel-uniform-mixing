import CyclePilotDuplicateExtend
import CyclePilotFullAntisymTuple

/-! A single marked root for all dyadic readouts. The ternary digit
uses the same signed-center separation as the two-prime construction. -/
noncomputable section
namespace CyclePilotDuplicateTop
open Finset CyclePilotTuple CyclePilotTernaryRepair CyclePilotPrimeList CyclePilotCompactEightfold
local instance (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def ExactLabel (ps : List PrimeNat) : Prop :=
  ∃ C : Tuple ps→Tuple ps×ZMod 3, Harmonic ps C ∧
    (∀ x y,C x=C y ↔ x=y ∨ x=neg ps y) ∧ (∀ x y,C x≠ -C y) ∧ ∀ x,(C x).2≠0

theorem Marked.exactLabel {ps : List PrimeNat} (D : Marked ps) : ExactLabel ps :=
  ⟨fun x=>(D.G x,D.W x),harmonic_pair _ _ _ D.main D.marker,D.decode,
    fun x y he=>D.noOpp x y (congrArg Prod.fst he),D.neverZero⟩

theorem Marked.ternary {ps : List PrimeNat} (D : Marked ps) (hp : ∀p∈ps,5≤p.val) :
    ExactLabel (three::ps) := by
  obtain ⟨A,_,hAh,hA⟩ := mask ps hp (2:ZMod 3) (by decide) (by decide)
  obtain ⟨s,hs0,hsn,hsh⟩ := mask_sign ps A hA hAh
  let C : Tuple (three::ps)→Tuple (three::ps)×ZMod 3 := fun x=>markedRepair s D.G D.W x.1 x.2
  have hcan := negTwo_inj ps (fun p h=>le_trans (by decide : 3≤5) (hp p h))
  refine ⟨C,?_,?_,?_,fun x=>D.neverZero _⟩
  · refine ⟨?_,?_⟩
    · intro x
      apply Prod.ext
      · change (∑ a : ZMod 3,repair s D.G a x)=0
        apply Prod.ext
        · change AddMonoidHom.fst (ZMod 3) (Tuple ps) (∑ a : ZMod 3,repair s D.G a x)=0
          rw [map_sum]
          have hz : ∑ a : ZMod 3,a=0 := by decide
          change (∑ a : ZMod 3,a*s x)=0
          rw [←sum_mul,hz,zero_mul]
        · change AddMonoidHom.snd (ZMod 3) (Tuple ps) (∑ a : ZMod 3,repair s D.G a x)=0
          rw [map_sum]
          exact scale3_sum (D.G x)
      · change (∑ _a : ZMod 3,D.W x)=0
        simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    · intro a
      apply harmonic_pair
      · apply harmonic_pair
        · simpa using harmonic_linear ps s (fun _=>0) hsh (harmonic_zero ps) a 0
        · exact harmonic_map ps D.G D.main (scale3Hom a)
      · exact D.marker
  · rintro ⟨a,x⟩ ⟨b,y⟩
    change ZMod 3 at a b
    have H := marked_repair_injective (neg ps) (zero ps) (neg_zero _) s hs0 hsn
      D.G D.W D.decode hcan D.avoidMinus a b x y
    simp only [← Prod.mk.injEq] at H
    exact H
  · exact fun x y=>marked_repair_no_opposite (zero ps) s hs0 D.G D.W D.noOpp
      hcan D.avoidPlus x.1 y.1 x.2 y.2

private theorem label_list (lo : List PrimeNat) (q : PrimeNat) (hq : 11≤q.val)
    (hlo : ∀p∈lo,3≤p.val) (hord : lo.Pairwise (fun p r=>p.val<r.val))
    (hlt : ∀p∈lo,p.val<q.val) : ExactLabel (lo++[q]) := by
  have ge5 (p : PrimeNat) (hp : 3<p.val) : 5≤p.val := by
    by_contra! h
    have e : p.val=4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (e ▸ p.property)
  by_cases h3 : three∈lo
  · cases lo with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hl,ho⟩ := List.pairwise_cons.mp hord
      have he : p=three := by
        rcases List.mem_cons.mp h3 with e|e
        · exact e.symm
        · exact False.elim ((not_lt_of_ge (hlo p (by simp))) (hl _ e))
      subst p
      have hp (r : PrimeNat) (hr : r∈ps) := ge5 r (hl r hr)
      obtain ⟨D⟩ := marked_list ps q hq hp ho (fun r hr=>hlt r (List.mem_cons_of_mem _ hr))
      apply D.ternary
      intro r hr
      rcases List.mem_append.mp hr with h|h
      · exact hp r h
      · simp only [List.mem_singleton] at h
        subst r; omega
  · have hp (r : PrimeNat) (hr : r∈lo) : 5≤r.val := by
      apply ge5
      apply lt_of_le_of_ne (hlo r hr)
      intro e
      exact h3 ((show r=three from Subtype.ext e.symm) ▸ hr)
    obtain ⟨D⟩ := marked_list lo q hq hp hord hlt
    exact D.exactLabel

theorem marked_root {N : ℕ} [NeZero N] (ho : Odd N) (hsq : Squarefree N)
    (hlarge : ∃ p : ℕ,p.Prime ∧ p∣N ∧ 11≤p) :
    Nonempty (RootData N (Tuple (orderedPrimes N)) (Tuple (orderedPrimes N))) := by
  obtain ⟨p,hp,hd,h11⟩ := hlarge
  have hn := Nat.le_of_dvd (NeZero.pos N) hd
  obtain ⟨lo,q,he,hord,hlt⟩ := ordered_split N (by omega)
  have hq : 11≤q.val := by
    have hmem := (prime_mem N ⟨p,hp⟩).mpr hd
    rw [he] at hmem
    rcases List.mem_append.mp hmem with h|h
    · exact h11.trans (hlt _ h).le
    · simp only [List.mem_singleton] at h
      exact h11.trans (congrArg Subtype.val h).le
  have hall : ∀r∈orderedPrimes N,3≤r.val :=
    fun r hr=>odd_prime_divisor_ge_three ho r ((prime_mem N r).mp hr)
  have hlo := fun r hr=>hall r (he ▸ List.mem_append_left [q] (show r∈lo from hr))
  have hc : ExactLabel (orderedPrimes N) := he.symm ▸ label_list lo q hq hlo hord hlt
  obtain ⟨C,hC,hCi,hCn,hCm⟩ := hc
  have hu : ∃ U : Tuple (orderedPrimes N)→Tuple (orderedPrimes N),
      Harmonic _ U ∧ Function.Injective U ∧ ∀ x,U (neg _ x)= -U x := by
    rw [he]
    exact full_antisym_tuple q q lo hlo (by omega) le_rfl hord hlt
  obtain ⟨U,hU,hUi,hUr⟩ := hu
  exact ⟨actualTuple (orderedPrimes N) ho hsq C U U hC hCi hCn hCm hU hUi hUr hU hUi hUr hall⟩

#print axioms Marked.ternary
#print axioms marked_root
end CyclePilotDuplicateTop
