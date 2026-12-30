import CyclePilotProjectionCyclotomic
import CyclePilotProjectionFibres

open scoped BigOperators
namespace CyclePilotProjection
open Finset

theorem prime_dvd_list_prod {r : ℕ} (hr : Nat.Prime r) (xs : List ℕ)
    (hd : r ∣ xs.prod) : ∃ q ∈ xs, r ∣ q := by
  induction xs with
  | nil =>
    have hh : r ∣ 1 := hd
    exact False.elim (hr.ne_one (Nat.dvd_one.mp hh))
  | cons q qs ih =>
    rw [List.prod_cons, hr.dvd_mul] at hd
    rcases hd with hh|hh
    · exact ⟨q,by simp,hh⟩
    · obtain ⟨a,ha,hda⟩ := ih hh
      exact ⟨a, by simp [ha], hda⟩

/-- No finite-group exponent hypothesis, and no cancellation of any
prime scalar in the target: use the additive order of a hypothetical
nonzero value and a prime dividing that order. -/
theorem excluded_prime_products_annihilate {A : Type*} [AddCommGroup A]
    (xs : List ℕ) (hne : xs ≠ [])
    (hp : ∀ p ∈ xs, Nat.Prime p) (x : A)
    (hk : ∀ p ∈ xs, ((xs.filter (fun q => q ≠ p)).prod) • x = 0) : x = 0 := by
  by_contra hx
  have ho : addOrderOf x ≠ 1 := by simpa using hx
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd ho
  have hdiv (p : ℕ) (hmem : p ∈ xs) : r ∣ (xs.filter (fun q => q ≠ p)).prod :=
    dvd_trans hd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk p hmem))
  obtain ⟨p,hp'⟩ := List.exists_mem_of_ne_nil xs hne
  obtain ⟨q,hq,hdq⟩ := prime_dvd_list_prod hr _ (hdiv p hp')
  have hqx : q ∈ xs := (List.mem_filter.mp hq).1
  have hrq := (Nat.prime_dvd_prime_iff_eq hr (hp q hqx)).mp hdq
  have hrx : r ∈ xs := hrq ▸ hqx
  obtain ⟨s,hs,hds⟩ := prime_dvd_list_prod hr _ (hdiv r hrx)
  have hsx : s ∈ xs := (List.mem_filter.mp hs).1
  have hrs := (Nat.prime_dvd_prime_iff_eq hr (hp s hsx)).mp hds
  have hne' : s ≠ r := by simpa using (List.mem_filter.mp hs).2
  exact hne' hrs.symm

theorem cyclic_constant_fibres_pair_zero' {N p q : ℕ} [NeZero N]
    {A : Type*} [AddCommGroup A] (hn : q*p=N)
    (v : ZMod N → ℤ) (f : ZMod N → A)
    (hv : shift (q : ZMod N) v = v)
    (hf : ∀ j, ∑ l : Fin p, f (j+(l:ℕ) • (q : ZMod N)) = 0) :
    pair v f = 0 := by
  subst N
  exact cyclic_constant_fibres_pair_zero v f hv hf

/-- Full-root relation soundness in arbitrary additive groups for a
nonempty list containing exactly the prime divisors of N (duplicates
do not matter). No CRT coordinates and no torsion restrictions. -/
theorem full_root_label_soundness {N : ℕ} [NeZero N]
    {A : Type*} [AddCommGroup A]
    (xs : List ℕ) (hne : xs ≠ [])
    (hxs : ∀ p, p ∈ xs ↔ Nat.Prime p ∧ p ∣ N)
    (v : ZMod N → ℤ) (f : ZMod N → A)
    (hv : fourier v 1 = 0)
    (hf : ∀ p ∈ xs, ∀ j, ∑ l : Fin p, f (j+(l:ℕ) • ((N/p:ℕ):ZMod N)) = 0) :
    pair v f = 0 := by
  apply excluded_prime_products_annihilate xs hne (fun p hp => ((hxs p).mp hp).1)
  intro p hp
  let ps : List (ℕ × ZMod N) :=
    (xs.filter (fun q => q ≠ p)).map (fun q => (q,((N/q:ℕ):ZMod N)))
  have hcover (r : ℕ) (hr : Nat.Prime r) (hd : r ∣ N) (hrp : r ≠ p) :
      (r,((N/r:ℕ):ZMod N)) ∈ ps := by
    apply List.mem_map.mpr
    exact ⟨r, List.mem_filter.mpr ⟨(hxs r).mpr ⟨hr,hd⟩, by simpa using hrp⟩, rfl⟩
  have hinv := prime_excluded_invariance v hv p ps hcover
  have hz := cyclic_constant_fibres_pair_zero'
    (Nat.div_mul_cancel ((hxs p).mp hp).2) (projection ps v) f hinv (hf p hp)
  have hpair := projection_pair ps v f (by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact hf q (List.mem_filter.mp hq).1)
  rw [hpair] at hz
  have hm : mass ps = (xs.filter (fun q => q ≠ p)).prod := by
    unfold mass ps
    rw [List.map_map]
    change (List.map id (xs.filter (fun q => q ≠ p))).prod = _
    rw [List.map_id]
  rw [hm, natCast_zsmul] at hz
  exact hz

#print axioms prime_dvd_list_prod
#print axioms excluded_prime_products_annihilate
#print axioms cyclic_constant_fibres_pair_zero'
#print axioms full_root_label_soundness

end CyclePilotProjection

