import WheelPuncturedPrefixBound
import WheelPuncturedAllRouting

noncomputable section
namespace WheelPuncturedPrefixRouting
open scoped BigOperators
open Finset CyclePilotCoreEnvelope CyclePilotCoreFiniteRetarget WheelPuncturedBaseRouting
open WheelPuncturedAllRouting WheelPuncturedPrefixBound

def Base3 : Prop := ∀ (b:ℕ) [NeZero b],Base b→3≤b→Budget b 3 (need b powers)
def Base11 : Prop := ∀ (b:ℕ) [NeZero b],Base b→3≤b→Budget (b*11) 3 (need (b*11) powers)

/-- Only two small predecessor primes can precede the last prime
below nineteen. A one-third initial budget and one exact thirteen
step certify the one-fifth bound for every small predecessor. -/
theorem prefix_all (B3:Base3) (B11:Base11)
    (P11:Budget 11 3 ∅) (P13:Budget 13 3 ∅)
    (P39:HasMargin 39 (1/5) ∅) : Prefix5 := by
  intro b a _ T hb hT hprod ha
  letI : NeZero b := ⟨(base_pos b hb).ne'⟩
  have hbo:=base_odd b hb
  have hbcase:b=1∨3≤b := by
    obtain ⟨k,hk⟩:=hbo; omega
  have ht:T=∅∨T={11}∨T={13}∨T={11,13} := by
    by_cases h11:11∈T <;> by_cases h13:13∈T
    · right; right; right
      ext p; simp only [mem_insert,mem_singleton]
      exact ⟨hT p,fun h=>h.elim (fun e=>e ▸ h11) (fun e=>e ▸ h13)⟩
    · right; left
      ext p; simp only [mem_singleton]
      exact ⟨fun hp=>(hT p hp).resolve_right (fun e=>h13 (e ▸ hp)),fun e=>e ▸ h11⟩
    · right; right; left
      ext p; simp only [mem_singleton]
      exact ⟨fun hp=>(hT p hp).resolve_left (fun e=>h11 (e ▸ hp)),fun e=>e ▸ h13⟩
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp; rcases hT p hp with e|e
      · exact h11 (e ▸ hp)
      · exact h13 (e ▸ hp)
  rcases ht with rfl|rfl|rfl|rfl
  · simp at hprod
    subst a
    exact (HasMargin.thin (B3 b hb ha) ∅ (empty_subset _)).retarget hbo (by simp)
      _ (by norm_num) (by norm_num)
  · simp at hprod
    subst a
    rcases hbcase with rfl|hb3
    · simpa [Budget] using (HasMargin.thin P11 ∅ (empty_subset _)).retarget (by decide) (by simp)
        (1/5) (by norm_num) (by norm_num)
    · exact (HasMargin.thin (B11 b hb hb3) ∅ (empty_subset _)).retarget (hbo.mul (by decide)) (by simp)
        _ (by norm_num) (by norm_num)
  · simp at hprod
    subst a
    rcases hbcase with rfl|hb3
    · simpa [Budget] using P13.retarget (by decide) (by simp) (1/5) (by norm_num) (by norm_num)
    · by_cases h3:b=3
      · subst b; exact P39
      · have hb5:5≤b := by obtain ⟨k,hk⟩:=hbo; omega
        exact prefix13 hb5 hbo (base_coprime b 13 hb (by decide) (by decide)) (B3 b hb hb3)
  · simp at hprod
    subst a
    have hc13:(b*11).Coprime 13 := (base_coprime b 13 hb (by decide) (by decide)).mul_left (by decide)
    rcases hbcase with rfl|hb3
    · have H : Budget 11 3 (need 11 powers) := by simpa [need] using P11
      simpa [mul_assoc] using prefix13 (m:=11) (by decide) (by decide) (by decide) H
    · have h := prefix13 (m:=b*11) (by omega) (hbo.mul (by decide)) hc13 (B11 b hb hb3)
      simpa [mul_assoc] using h

#print axioms prefix_all
end WheelPuncturedPrefixRouting
