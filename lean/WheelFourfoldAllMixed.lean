import WheelFourfoldMixedTuple
import CyclePilotFourfoldAllMixed
open scoped BigOperators
noncomputable section
namespace CyclePilotPrimeList
open WheelOddFamilies WheelFourfoldPrimePower CyclePilotTuple CyclePilotAxis CyclePilotRadical CyclePilotFourfoldSectorUAM
variable {N M : ℕ} [NeZero N] [NeZero M] [NeZero (M*N)] [NeZero (4*(M*N))]
private theorem tuple_odd_wheel (ps:List PrimeNat) (hp:∀p∈ps,Odd p.val) : Odd (Fintype.card (Tuple ps)) := by
  rw [card_tuple]
  induction ps with
  | nil=>simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hp p (by simp)).mul (ih (fun q h=>hp q (by simp [h])))
theorem wheel_fourfold_list
    (hN : 7≤N) (hoN : Odd N) (hsq : Squarefree N) (hoM : Odd M)
    (hcover : ∀ p : ℕ,Nat.Prime p → p∣M*N → p∣N)
    (lo : List PrimeNat) (r q : PrimeNat)
    (he : orderedPrimes N=lo++[r]) (hne : lo≠[])
    (hlo : ∀p∈lo,3≤p.val) (hr : 3≤r.val) (hrq : r.val≤q.val)
    (hq : q.val<2*r.val) (hord : lo.Pairwise (fun p q=>p.val<q.val))
    (hlt : ∀p∈lo,p.val<r.val)
    (G : Tuple (lo++[r])→Tuple (lo++[q]))
    (hG : Harmonic _ G) (hGi : ∀ x y,G x=G y ↔ x=y ∨ x=neg _ y)
    (hGneg : ∀ x y,G x≠ -G y) :
    ∀ B0:ℝ,0≤B0→lateLaw (4*(M*N)) B0 := by
  obtain ⟨U,hU,hUi,hUr⟩ := full_antisym_tuple r q lo hlo hr hrq hord hlt
  obtain ⟨V,hV,hVi,hVr⟩ := full_antisym_tuple r r lo hlo hr le_rfl hord hlt
  have hFc := tuple_card_last_gt_one lo q
  have hNcard := ordered_product N hsq
  rw [he] at hNcard
  simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at hNcard
  have hP : 3≤(lo.map Subtype.val).prod := by
    cases lo with
    | nil => exact False.elim (hne rfl)
    | cons p ps =>
      change 3≤p.val*(ps.map Subtype.val).prod
      have h := tuple_length_positive ps
      have h3 := hlo p (List.mem_cons_self ..)
      nlinarith
  have hFn : Fintype.card (Tuple (lo++[q]))<2*N-2 := by
    simp only [card_tuple,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have h : q.val+1≤2*r.val := by omega
    have hh := Nat.mul_le_mul_left (lo.map Subtype.val).prod h
    rw [Nat.mul_add,mul_one,show (lo.map Subtype.val).prod*(2*r.val)=2*N by rw [← hNcard]; ring] at hh
    omega
  have hall : ∃ (G U : Tuple (orderedPrimes N)→Tuple (lo++[q]))
      (V : Tuple (orderedPrimes N)→Tuple (orderedPrimes N)),
      Harmonic _ G ∧ (∀ x y,G x=G y ↔ x=y ∨ x=neg _ y) ∧ (∀ x y,G x≠ -G y) ∧
      Harmonic _ U ∧ Function.Injective U ∧ (∀ x,U (neg _ x)=-U x) ∧
      Harmonic _ V ∧ Function.Injective V ∧ (∀ x,V (neg _ x)=-V x) := by
    rw [he]
    exact ⟨G,U,V,hG,hGi,hGneg,hU,hUi,hUr,hV,hVi,hVr⟩
  obtain ⟨GG,UU,VV,hGG,hGGi,hGGn,hUU,hUUi,hUUr,hVV,hVVi,hVVr⟩ := hall
  have hFo : Odd (Fintype.card (Tuple (lo++[q]))) := by
    apply tuple_odd_wheel
    intro p hp
    have h3 : 3≤p.val := by
      rcases List.mem_append.mp hp with h|h
      · exact hlo p h
      · have hqeq:p=q := by simpa using h
        subst p; omega
    exact p.property.odd_of_ne_two (by omega)
  exact tuple_late hN hoN hsq hoM hcover (lo++[q]) hFc hFn hFo
    GG UU VV hGG hGGi hGGn hUU hUUi hUUr hVV hVVi hVVr

theorem wheel_fourfold_squarefree_mixed
    (hN : 7≤N) (hoN : Odd N) (hsq : Squarefree N) (hnp : ¬ Nat.Prime N)
    (hoM : Odd M) (hcover : ∀p : ℕ,Nat.Prime p → p∣M*N → p∣N) :
    ∀ B0:ℝ,0≤B0→lateLaw (4*(M*N)) B0 := by
  by_cases h3 : 3∣N
  · have hother : ∃ p : ℕ,Nat.Prime p ∧ p∣N ∧ 5≤p := by
      by_contra! h
      have hs : N.primeFactors={3} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hp
          have hpp := Nat.mem_primeFactors.mp hp
          have hp3 := odd_prime_divisor_ge_three hoN ⟨p,hpp.1⟩ hpp.2.1
          change 3≤p at hp3
          have hp5 := h p hpp.1 hpp.2.1
          by_contra! hn
          have he : p=4 := by omega
          rw [he] at hpp
          exact (by decide : ¬Nat.Prime 4) hpp.1
        · rintro rfl
          exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne N)).mpr ⟨by decide,h3⟩
      have hn := Nat.prod_primeFactors_of_squarefree hsq
      rw [hs,Finset.prod_singleton] at hn
      exact hnp (hn ▸ (by decide : Nat.Prime 3))
    obtain ⟨lo,r,he,hlo,hr,hord,hlt⟩ := ordered_ternary_split hoN h3 hother
    by_cases hr7 : 7≤r.val
    · obtain ⟨q,hq1,hq2,G,hG,hGi,hGn⟩ := signed_ternary_label r lo hlo hr7 hord hlt
      have hlo' : ∀p∈three::lo,3≤p.val := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|h
        · decide
        · exact (hlo p h).trans' (by decide)
      have hlt' : ∀p∈three::lo,p.val<r.val := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|h
        · change 3<r.val
          omega
        · exact hlt p h
      have hord' : (three::lo).Pairwise (fun p q=>p.val<q.val) :=
        List.pairwise_cons.mpr ⟨fun p hp=>by change 3<p.val; have := hlo p hp; omega,hord⟩
      exact wheel_fourfold_list hN hoN hsq hoM hcover (three::lo) r q he (by simp)
        hlo' (by omega) (by omega) hq2 hord' hlt' G hG hGi hGn
    · have hr5 : r.val=5 := by
        by_contra! h
        have h6 : r.val=6 := by omega
        have hp := r.property
        rw [h6] at hp
        exact (by decide : ¬Nat.Prime 6) hp
      have hlo0 : lo=[] := by
        cases lo with
        | nil => rfl
        | cons p ps =>
          have h := hlo p (List.mem_cons_self ..)
          have h' := hlt p (List.mem_cons_self ..)
          omega
      have hN15 := ordered_product N hsq
      rw [he,hlo0] at hN15
      change 3*(r.val*1)=N at hN15
      rw [hr5] at hN15
      have he' : N=15 := by omega
      subst N
      exact CyclePilotSmallSigned.root15_late M hoM hcover
  · obtain ⟨lo,r,he,hord,hlt⟩ := ordered_split N (by omega)
    have hlo5 (p : PrimeNat) (hp : p∈orderedPrimes N) : 5≤p.val := by
      have hd := (prime_mem N p).mp hp
      have hp3 := odd_prime_divisor_ge_three hoN p hd
      by_contra! hn
      by_cases he : p.val=3
      · exact h3 (he ▸ hd)
      · have h4 : p.val=4 := by omega
        have hh := p.property
        rw [h4] at hh
        exact (by decide : ¬Nat.Prime 4) hh
    have hlo : ∀p∈lo,5≤p.val := fun p h=>hlo5 p (he ▸ List.mem_append_left [r] h)
    have hr5 := hlo5 r (he ▸ List.mem_append_right lo (by simp))
    have hne : lo≠[] := by
      intro hn
      have hN' := ordered_product N hsq
      rw [he,hn] at hN'
      change r.val*1=N at hN'
      rw [mul_one] at hN'
      exact hnp (hN' ▸ r.property)
    have hr7 : 7≤r.val := by
      by_cases hh : r.val=6
      · have hp := r.property
        rw [hh] at hp
        exact False.elim ((by decide : ¬Nat.Prime 6) hp)
      · cases lo with
        | nil => exact False.elim (hne rfl)
        | cons p ps =>
          have h := hlo p (List.mem_cons_self ..)
          have h' := hlt p (List.mem_cons_self ..)
          omega
    obtain ⟨q,hq1,hq2,G,hG,hGi,hGn⟩ := signed_label r lo hlo hr7 hord hlt
    exact wheel_fourfold_list hN hoN hsq hoM hcover lo r q he hne
      (fun p h=>(hlo p h).trans' (by decide)) (by omega) (by omega) hq2 hord hlt G hG hGi hGn

theorem wheel_fourfold_mixed_radical {m : ℕ} [NeZero m] [NeZero (4*m)]
    (hm : 1<m) (ho : Odd m) (hnp : ¬ Nat.Prime (radical m)) :
    ∀ B0:ℝ,0≤B0→lateLaw (4*m) B0 := by
  intro B0 hB0
  letI : NeZero (excess m) := ⟨by
    have h := excess_mul_radical m
    intro he
    rw [he,zero_mul] at h
    omega⟩
  letI : NeZero (excess m*radical m) := ⟨by rw [excess_mul_radical]; exact NeZero.ne m⟩
  letI : NeZero (4*(excess m*radical m)) := ⟨by rw [excess_mul_radical]; exact NeZero.ne (4*m)⟩
  have hcover (p : ℕ) (hp : Nat.Prime p) (hd : p∣excess m*radical m) : p∣radical m := by
    rw [excess_mul_radical] at hd
    exact radical_prime_cover (NeZero.ne m) hp hd
  have hn : 7≤radical m := by
    have hh := radical_gt_one hm
    obtain ⟨k,hk⟩ := radical_odd ho
    by_contra! hc
    have he:radical m=3∨radical m=5 := by omega
    rcases he with he|he <;> rw [he] at hnp <;> exact hnp (by decide)
  exact (lateLaw_congr (congrArg (fun n : ℕ=>4*n) (excess_mul_radical m)) B0).mp
    (wheel_fourfold_squarefree_mixed (M:=excess m) hn (radical_odd ho) (radical_squarefree m)
      hnp (excess_odd ho) hcover B0 hB0)


#print axioms wheel_fourfold_mixed_radical
end CyclePilotPrimeList
