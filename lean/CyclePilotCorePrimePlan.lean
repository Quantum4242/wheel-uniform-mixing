import CyclePilotCorePrimeTail

/-! A small recursion on prime thresholds. The continuation quantifies over
all remaining finite prime sets. A missing small prime consumes no new law. -/
noncomputable section
namespace CyclePilotCoreEnvelope
open Finset CyclePilotCoreFiniteRetarget
variable {m n a b L U p k : ℕ} [NeZero m] [NeZero n] {ρ τ : ℚ} {P Q : Finset ℤ}

/-- Only a genuine order-three frequency needs extra moments. -/
def need (m : ℕ) (P : Finset ℤ) : Finset ℤ := if 3∣m then P else ∅

@[simp] theorem need_empty (m : ℕ) : need m ∅ = ∅ := by simp [need]

theorem need_sub (m : ℕ) (P : Finset ℤ) : need m P ⊆ P := by
  unfold need
  split <;> simp

def Finish (a L : ℕ) (ρ : ℚ) (P : Finset ℤ) : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n], L≤m → Odd m → Budget m ρ (need m P) →
    ∀ S, Fresh a m S → n=m*∏ p∈S,p → Budget n 9 ∅

def Gap (a b : ℕ) : Prop := ∀ i : Fin b, a < i.val → ¬Nat.Prime i.val
instance (a b : ℕ) : Decidable (Gap a b) := by unfold Gap; infer_instance

theorem Gap.next (g : Gap a b) {p : ℕ} (hp : p.Prime) (hlt : a<p) : b≤p := by
  by_contra! h
  exact g ⟨p,h⟩ hlt hp

omit [NeZero m] in
theorem Fresh.remove {S : Finset ℕ} (hs : Fresh a m S)
    (h : p∈S) (hmin : ∀ q∈S,p≤q) (g : Gap a b) :
    Fresh b (m*p) (S.erase p) := by
  intro q hq
  obtain ⟨hne,mem⟩ := mem_erase.mp hq
  obtain ⟨hq',_,hc⟩ := hs q mem
  exact ⟨hq',g.next hq' ((hs p h).2.1.trans_lt (lt_of_le_of_ne (hmin q mem) (Ne.symm hne))),
    hc.mul_left ((Nat.coprime_primes (hs p h).1 hq').mpr (Ne.symm hne))⟩

omit [NeZero m] [NeZero n] in
theorem split_product {S : Finset ℕ} (hn : n=m*∏ q∈S,q) (h : p∈S) :
    n=m*p*∏ q∈S.erase p,q := by rw [mul_assoc,mul_prod_erase _ (fun q : ℕ=>q) h,hn]

theorem Budget.bound [NeZero p] (H : Budget m ρ P)
    (hm : L≤m) (ho : Odd m) (h3 : 3∣m ∨ Q=∅) (hp : p.Prime) (hap : a≤p)
    (hc : m.Coprime p) (hL : 1<L) (ha : 11≤a) (hk : 1≤k) (hka : 2*k+3<a)
    (hl : 2*(k:ℚ)+1≤ρ) (hu : ρ≤2*(k:ℚ)+3)
    (hg : 0<(a:ℚ)-(ρ+1/(a-(2*k+3)))-ρ)
    (hb : B a L ρ (2*k+3) ≤ τ)
    (hin : 3∣m → k=1 → (p:ℤ)-3∈P) (hout : ∀ l∈Q,¬(p:ℤ)∣l) : Budget (m*p) τ Q := by
  have hpa : (a:ℚ)≤p := by exact_mod_cast hap
  have hka' : 2*(k:ℚ)+3<a := by exact_mod_cast hka
  have hρ : 0<ρ := by linarith [show (0:ℚ)≤k by positivity]
  have hgap : 2*(k:ℚ)+3=2*k+1+2 := by ring
  have hμ := meanBound _ _ _ _ _ hl hu hka' hpa hgap
  have hμ0 := (meanInterval _ _ _ _ hl hu (hka'.trans_le hpa)).1
  have hdiff : 0<(p:ℚ)-exceptionMean p ρ (2*k+1) (2*k+3)-ρ := by linarith
  have R := H.step (hL.trans_le hm) ho h3 hp (ha.trans hap) hc hk (hka.trans_le hap)
    hl hu hdiff hin hout
  have hkn : (0:ℚ)≤k := by positivity
  have hL' : (1:ℚ)<L := by exact_mod_cast hL
  have hm' : (L:ℚ)≤m := by exact_mod_cast hm
  apply R.weaken (ho.mul (hp.odd_of_ne_two (by omega)))
    (fun l h he=>hout l h (he.symm ▸ dvd_zero _)) _
    ((next_le_envelope _ _ _ _ _ _ _ hpa hm' hL' (by linarith) hl hu hgap hka' hg).trans hb)
  unfold nextReciprocal
  apply add_pos_of_pos_of_nonneg hρ
  have h₁ : 0≤exceptionMean p ρ (2*k+1) (2*k+3) := by linarith
  have h₂ : 0≤(p:ℚ)-exceptionMean p ρ (2*k+1) (2*k+3) := by linarith
  have h₃ : 0≤(p:ℚ)-ρ-1 := by linarith [show (2*(k:ℚ)+3)+1≤a by exact_mod_cast hka]
  have h₄ : 0<(m:ℚ)-1 := by linarith
  positivity

/-- Use the least remaining prime, however far it is above the threshold. -/
theorem Finish.take (next : Finish b U τ ∅) (g : Gap a b)
    (hL : 1<L) (hU : U≤L*a) (ha : 11≤a) (hk : 2≤k) (hka : 2*k+3<a)
    (hl : 2*(k:ℚ)+1≤ρ) (hu : ρ≤2*(k:ℚ)+3) (h9 : ρ≤9)
    (hg : 0<(a:ℚ)-(ρ+1/(a-(2*k+3)))-ρ)
    (hb : B a L ρ (2*k+3) ≤ τ) : Finish a L ρ ∅ := by
  intro m n _ _ hm ho H S hs hn
  rw [need_empty] at H
  rcases S.eq_empty_or_nonempty with h|h
  · simp only [h,prod_empty,mul_one] at hn
    subst n
    exact H.weaken ho (by simp) (by linarith [show (0:ℚ)≤k by positivity]) h9
  let p := S.min' h
  have mem := S.min'_mem h
  obtain ⟨hp,hap,hc⟩ := hs p mem
  let : NeZero p := ⟨hp.ne_zero⟩
  have D := H.bound (Q:=∅) hm ho (Or.inr rfl) hp hap hc hL ha (by omega : 1≤k) hka hl hu hg hb
    (by omega) (by simp)
  exact next (hU.trans (Nat.mul_le_mul hm hap)) (ho.mul (hp.odd_of_ne_two (by omega)))
    (by rw [need_empty]; exact D) _ (hs.remove mem (fun q hq=>S.min'_le q hq) g) (split_product hn mem)

#print axioms Budget.bound
#print axioms Finish.take
end CyclePilotCoreEnvelope
