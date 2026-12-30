import WheelSquareLaw

noncomputable section
namespace WheelSquareBudget
open scoped BigOperators
open Finset CyclePilotCharacterWindow CyclePilotCorrelation WheelPhaseLaw WheelOddFamilies WheelCycleLift
open CyclePilotProjection CyclePilotAxis CyclePilotPrimeList CyclePilotTuple CyclePilotFullRootLabel
open WheelSquareLaw WheelRationalKernel
local instance (p:PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

theorem adjacent_factors {n s:ℕ} (hs:1≤s) (he:n+1=s^2) : (s-1)*(s+1)=n := by
  have h : s-1+1=s := Nat.sub_add_cancel hs
  nlinarith

theorem prime_bound {n s p:ℕ} (hs:2≤s) (he:n+1=s^2)
    (hp:p.Prime) (hd:p∣n) : p≤s+1 := by
  rw [← adjacent_factors (by omega) he] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact (Nat.le_of_dvd (by omega : 0<s-1) h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) h

theorem compression_budget {n s r m k:ℕ} (hs:2≤s) (he:n+1=s^2)
    (hr:r≤s+1) (hk:k*r=n) (hgap:m+2≤r) :
    k*m+2*(s-1)≤n := by
  have hk' : s-1≤k := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_right h (by omega : 0<s+1)
    rw [adjacent_factors (by omega) he] at hh
    have hle := Nat.mul_le_mul_left k hr
    omega
  have hprod := Nat.mul_le_mul_left k hgap
  rw [mul_add,hk] at hprod
  omega

theorem real_budget {n s l m:ℕ} (hs:12≤s) (he:s=2*l+2) (hN:n+1=s^2)
    (hb:m+2*(s-1)≤n) : (m:ℝ)<((n:ℝ)-2)*rho l := by
  have hh := (budget hs he).2.2
  have hNR : (n:ℝ)+1=(s:ℝ)^2 := by exact_mod_cast hN
  have hR : (m:ℝ)+2*((s:ℝ)-1)≤n := by
    have h' : (m:ℝ)+2*((s-1:ℕ):ℝ)≤n := by exact_mod_cast hb
    rwa [Nat.cast_sub (by omega : 1≤s)] at h'
  have hne : (n:ℝ)-2=(s:ℝ)^2-3 := by linarith
  rw [hne]
  linarith

theorem square_q {n s:ℕ} (hN:n+1=s^2) : q n=(s:ℝ) := by
  unfold q
  have h : (n:ℝ)+1=(s:ℝ)^2 := by exact_mod_cast hN
  rw [h,Real.sqrt_sq (by positivity)]
  <;> positivity

/-- Reuses the published prime-axis relation certificate and the
certified interpolation theorem. Only a compressed harmonic label
needs to be constructed. -/
theorem square_from_axes {n s l:ℕ} [NeZero n] [NeZero s] {F:Type}
    [Fintype F] [DecidableEq F] [AddCommGroup F]
    (hn:9≤n) (ho:Odd n) (hsq:Squarefree n) (hs:12≤s) (he:s=2*l+2) (hN:n+1=s^2)
    (g:Coordinates n→F)
    (href:∀ x,g (fun i=> -x i)=g x)
    (hG:∀ x i,∑ y:ZMod i.val,g (Function.update x i y)=0)
    (hi:∀ x y,g x=g y→y=x∨y=(fun i=> -x i))
    (hF:Odd (Fintype.card F)) (hm:1<Fintype.card F)
    (hbudget:Fintype.card F+2*(s-1)≤n) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨hr,hinj⟩ := odd_squarefree_axis_certificate (by omega : 1<n) ho hsq g href hG hi
  let f := fun j:ZMod n=>g (primeCoordinates j)
  have hf : sound lam f := by
    intro w hw
    apply hr w
    simp only [freq] at hw
    simp only [eigenvalue_real]
    exact_mod_cast hw
  apply square_from_labels ho hn he (by omega) (square_q hN) f hf hF _ hm
    (real_budget hs he hN hbudget) B hB
  intro i j _ _ hij hij' hh
  exact (hinj i j hh).elim (fun h=>hij h.symm) (fun h=>hij' (by rw [h,_root_.neg_neg]))

private theorem tuple_odd (ps:List PrimeNat) (hp:∀p∈ps,Odd p.val) :
    Odd (Fintype.card (Tuple ps)) := by
  rw [card_tuple]
  induction ps with
  | nil=>simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hp p (by simp)).mul (ih (fun q h=>hp q (by simp [h])))

/-- All squarefree odd square-clock rims without a ternary factor. -/
theorem squarefree_large_primes {n s l:ℕ} [NeZero n] [NeZero s]
    (ho:Odd n) (hsq:Squarefree n) (hs:12≤s) (he:s=2*l+2) (hN:n+1=s^2)
    (hmin:∀ p:ℕ,p.Prime→p∣n→5≤p) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  have hn:9≤n := by nlinarith
  obtain ⟨lo,r,he',hord,hlt⟩ := ordered_split n (by omega)
  have hp (p:PrimeNat) (h:p∈orderedPrimes n) := hmin p p.property ((prime_mem n p).mp h)
  have hlo:∀ p∈lo,5≤p.val := fun p h=>hp p (he' ▸ List.mem_append_left [r] h)
  have hr:5≤r.val := hp r (he' ▸ List.mem_append_right lo (by simp))
  have hprod := ordered_product n hsq
  rw [he',List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hprod
  have hrr : r.val≤s+1 := prime_bound (by omega) hN r.property ((prime_mem n r).mp
    (he' ▸ List.mem_append_right lo (by simp)))
  obtain ⟨m,hmr,hmcard,hmlo⟩ := choose_top_all r hr lo hlt
  have hlo_ne : lo≠[] := by
    intro h
    simp [h] at hprod
    nlinarith
  have hm5:5≤m.val := by
    cases lo with
    | nil=>contradiction
    | cons a ps=>exact (hlo a (by simp)).trans (hmlo a (by simp))
  have hmOdd := m.property.odd_of_ne_two (by omega)
  have hrOdd := r.property.odd_of_ne_two (by omega)
  have hgap:m.val+2≤r.val := by
    obtain ⟨a,ha⟩:=hmOdd; obtain ⟨b,hb⟩:=hrOdd; omega
  have hchar:ringChar (ZMod r.val)≠2 := by rw [ringChar.eq (ZMod r.val) r.val]; omega
  have hunit:(r.val:ZMod m.val)≠0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff r.val m.val).1 h
    rcases (Nat.dvd_prime r.property).1 hd with hh|hh
    · exact m.property.ne_one hh
    · omega
  obtain ⟨g,hgs,hg⟩ := CyclePilotReflectionAxis.exists_top (Q:=ZMod r.val) (F:=ZMod m.val) hchar
    (by simpa using hmcard) (by simpa using hunit)
  obtain ⟨G,hG,hi⟩ := label_from_top r m lo hlo hr hord hmlo hlt g hgs hg
  let F:=Tuple (lo++[m])
  have hcard:Fintype.card F=(lo.map Subtype.val).prod*m.val := by
    simp [F,card_tuple,List.map_append,List.prod_append]
  have hb:Fintype.card F+2*(s-1)≤n := by
    rw [hcard]; exact compression_budget (by omega) hN hrr hprod hgap
  have hF:Odd (Fintype.card F) := by
    apply tuple_odd
    intro p hp'
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with hp'|rfl
    · exact p.property.odd_of_ne_two (by have := hlo p hp'; omega)
    · exact hmOdd
  have hm':1<Fintype.card F := tuple_card_last_gt_one lo m
  have hpack:∃ G':Tuple (orderedPrimes n)→F,Harmonic _ G' ∧
      ∀ x y,G' x=G' y↔x=y∨x=neg _ y := by
    rw [he']; exact ⟨G,hG,hi⟩
  obtain ⟨G',hG',hi'⟩ := hpack
  let g := fun x:Coordinates n=>G' (packCoordinates x)
  have hinj (x y:Coordinates n):g x=g y↔y=x∨y=(fun i=> -x i) := reflect_coordinates G' hi' x y
  exact square_from_axes hn ho hsq hs he hN g
    (fun x=>(hinj _ _).mpr (Or.inr (by funext i; simp))) (harmonic_coordinates G' hG')
    (fun x y h=>(hinj x y).mp h) hF hm' hb B hB

theorem squarefree_ternary {n s l:ℕ} [NeZero n] [NeZero s] (ho:Odd n) (hsq:Squarefree n)
    (hs:12≤s) (he:s=2*l+2) (hN:n+1=s^2) (h3:3∣n) (hother:∃p:ℕ,Nat.Prime p∧p∣n∧5≤p)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  classical
  have hn:9≤n := by nlinarith
  obtain ⟨lo,r,hsplit,hlo,hr,hord,hlt⟩ := ordered_ternary_split ho h3 hother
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
    rw [hsplit,hlo0] at hN
    change 3*(r.val*1)=n at hN
    rw [hr5] at hN
    have hn15 : n=15 := by omega
    nlinarith
  obtain ⟨a,ha,ha1,ha2⟩ := CyclePilotStrongBertrand.for_prime r.val r.property hr7
  obtain ⟨m,hm1,hmr,hmlo⟩ := choose_ternary_top r lo hlt ⟨⟨a,ha⟩,ha1,ha2⟩
  obtain ⟨G,hG,hi⟩ := label_ternary_strict_given r m lo hlo hr7 hord hlt hmlo hmr hm1
  let F:=Tuple (three::(lo++[m]))
  have hprod:=ordered_product n hsq
  rw [hsplit] at hprod
  simp only [List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mul_one] at hprod
  change 3*((lo.map Subtype.val).prod*r.val)=n at hprod
  have hpr: (3*(lo.map Subtype.val).prod)*r.val=n := by rw [mul_assoc,hprod]
  have hrr:r.val≤s+1 := prime_bound (by omega) hN r.property ((prime_mem n r).mp
    (hsplit ▸ List.mem_cons_of_mem _ (List.mem_append_right lo (by simp))))
  have hmOdd:=m.property.odd_of_ne_two (by omega)
  have hrOdd:=r.property.odd_of_ne_two (by omega)
  have hgap:m.val+2≤r.val := by
    obtain ⟨a,ha⟩:=hmOdd; obtain ⟨b,hb⟩:=hrOdd; omega
  have hcard:Fintype.card F=(3*(lo.map Subtype.val).prod)*m.val := by
    dsimp [F]
    simp only [card_tuple,List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_nil,List.prod_nil,mul_one]
    change 3*((lo.map Subtype.val).prod*m.val)=_
    ring
  have hbudget:Fintype.card F+2*(s-1)≤n := by
    rw [hcard]
    exact compression_budget (by omega) hN hrr hpr hgap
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
    rw [hsplit]; exact ⟨G,hG,hi⟩
  obtain ⟨G',hG',hi'⟩ := hpack
  let g : Coordinates n→F := fun x=>G' (packCoordinates x)
  have hinj (x y:Coordinates n) : g x=g y↔y=x∨y=(fun i=> -x i) := reflect_coordinates G' hi' x y
  exact square_from_axes hn ho hsq hs he hN g
    (fun x=>(hinj _ _).mpr (Or.inr (by funext i; simp))) (harmonic_coordinates G' hG')
    (fun x y h=>(hinj x y).mp h) hoddF hm' hbudget B hB

theorem squarefree_all {n s l:ℕ} [NeZero n] [NeZero s] (ho:Odd n) (hsq:Squarefree n)
    (hs:12≤s) (he:s=2*l+2) (hN:n+1=s^2) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  by_cases h3:3∣n
  · have hother:∃p:ℕ,p.Prime∧p∣n∧5≤p := by
      by_contra h
      have hpf:n.primeFactors={3} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hp
          have hh:=Nat.mem_primeFactors.mp hp
          rcases odd_prime_ge_five_or_three ho ⟨p,hh.1⟩ hh.2.1 with h'|h'
          · exact h'
          · exact False.elim (h ⟨p,hh.1,hh.2.1,h'⟩)
        · rintro rfl
          exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)).mpr ⟨by decide,h3⟩
      have hprod:=Nat.prod_primeFactors_of_squarefree hsq
      rw [hpf,Finset.prod_singleton] at hprod
      nlinarith
    exact squarefree_ternary ho hsq hs he hN h3 hother B hB
  · apply squarefree_large_primes ho hsq hs he hN _ B hB
    intro p hp hd
    rcases odd_prime_ge_five_or_three ho ⟨p,hp⟩ hd with h|h
    · change p=3 at h; exact False.elim (h3 (h ▸ hd))
    · exact h

#print axioms squarefree_ternary
#print axioms squarefree_all
#print axioms prime_bound
#print axioms compression_budget
#print axioms real_budget
#print axioms square_from_axes
#print axioms squarefree_large_primes
end WheelSquareBudget
