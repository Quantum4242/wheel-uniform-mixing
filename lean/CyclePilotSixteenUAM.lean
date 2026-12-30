import CyclePilotSixteenTop
import CyclePilotDyadicPhysicalUAM
/-! Exact D16 quarter rows and physical uniform mixing for all p^(k+1). -/
noncomputable section
namespace CyclePilotSixteenUAM
open scoped BigOperators
open Finset CyclePilotDyadicPhysical CyclePilotSixteenTop
open CyclePilotEightfoldSmall CyclePilotFourfoldPowerTags
open CyclePilotProductCharacters CyclePilotFourfoldPrimeUAM AddChar
variable {h k : ℕ} (T : Top7 h)
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "mp" => (q*p)
local notation "A" => (Fin k→ZMod p)
local notation "B" => (ZMod p×ZMod 7)
local notation "G" => (A×B)

def base (i : ℕ) (c : ZMod mp) : G×G :=
  if i=0 then (cpack T.toTop c,0)
  else if i=1 then (0,reg 1 c)
  else if i=2 then (reg 1 c,0)
  else if i=3 then (0,reg 2 c)
  else (spack T.toTop c,0)

theorem base_zero (i : ℕ) (hi : i≤4) (c : ZMod mp) :
    base T i c=0 ↔ i=4 ∧ c=0 := by
  rw [Prod.ext_iff]
  interval_cases i <;> simp [base,cpack_nonzero,reg_nonzero 1 (by decide) (by decide),reg_nonzero 2 (by decide) (by decide),spack_zero_iff]

theorem base_eq (i j : ℕ) (hi : i≤4) (hj : j≤4) (hp : i%2=j%2)
    (c d : ZMod mp) (he : base T i c=base T j d) : i=j ∧ (c=d ∨ (i=0 ∧ c=-d)) := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  interval_cases i <;> interval_cases j <;> norm_num at hp
  · have hc := (cpack_eq T.toTop c d).mp (by simpa [base] using hf)
    exact ⟨rfl,hc.elim Or.inl (fun h=>Or.inr ⟨rfl,h⟩)⟩
  · exact False.elim (cpack_reg_ne T _ _ (by simpa [base] using hf))
  · exact False.elim (cpack_spack_ne T.toTop _ _ (by simpa [base] using hf))
  · obtain ⟨hij,hcd⟩ := reg_eq 1 1 (by decide) (by decide) c d (by simpa [base] using hs)
    exact ⟨rfl,Or.inl hcd⟩
  · obtain ⟨hij,hcd⟩ := reg_eq 1 2 (by decide) (by decide) c d (by simpa [base] using hs)
    omega
  · exact False.elim (cpack_reg_ne T _ _ (by simpa [base] using hf.symm))
  · obtain ⟨hij,hcd⟩ := reg_eq 1 1 (by decide) (by decide) c d (by simpa [base] using hf)
    exact ⟨rfl,Or.inl hcd⟩
  · exact False.elim (spack_reg_ne T 1 (by decide) (by decide) _ _ (by simpa [base] using hf.symm))
  · obtain ⟨hij,hcd⟩ := reg_eq 2 1 (by decide) (by decide) c d (by simpa [base] using hs)
    omega
  · obtain ⟨hij,hcd⟩ := reg_eq 2 2 (by decide) (by decide) c d (by simpa [base] using hs)
    exact ⟨rfl,Or.inl hcd⟩
  · exact False.elim (cpack_spack_ne T.toTop _ _ (by simpa [base] using hf.symm))
  · exact False.elim (spack_reg_ne T 1 (by decide) (by decide) _ _ (by simpa [base] using hf))
  · exact ⟨rfl,Or.inl (spack_inj T.toTop (by simpa [base] using hf))⟩

theorem base_neg_eq (i j : ℕ) (hi : i≤4) (hj : j≤4) (hp : i%2=j%2)
    (c d : ZMod mp) (he : base T i c= -base T j d) : i=j ∧ i=4 ∧ c=-d := by
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  interval_cases i <;> interval_cases j <;> norm_num at hp
  · exact False.elim (cpack_ne_neg T.toTop c d (by simpa [base] using hf))
  · exact False.elim (cpack_reg_ne_neg T _ _ (by simpa [base] using hf))
  · exact False.elim (cpack_spack_ne T.toTop c (-d) (by rw [spack_reflect]; simpa [base] using hf))
  · exact False.elim (reg_ne_neg 1 1 (by decide) (by decide) c d (by simpa [base] using hs))
  · exact False.elim (reg_ne_neg 1 2 (by decide) (by decide) c d (by simpa [base] using hs))
  · exact False.elim (cpack_reg_ne_neg T _ _ (by simpa [base] using (congrArg Neg.neg hf).symm))
  · exact False.elim (reg_ne_neg 1 1 (by decide) (by decide) c d (by simpa [base] using hf))
  · exact False.elim (spack_reg_ne_neg T 1 (by decide) (by decide) _ _ (by simpa [base] using (congrArg Neg.neg hf).symm))
  · exact False.elim (reg_ne_neg 2 1 (by decide) (by decide) c d (by simpa [base] using hs))
  · exact False.elim (reg_ne_neg 2 2 (by decide) (by decide) c d (by simpa [base] using hs))
  · exact False.elim (cpack_spack_ne T.toTop d (-c) (by rw [spack_reflect]; simpa [base] using (congrArg Neg.neg hf).symm))
  · exact False.elim (spack_reg_ne_neg T 1 (by decide) (by decide) _ _ (by simpa [base] using hf))
  · exact ⟨rfl,rfl,spack_inj T.toTop (by rw [spack_reflect]; simpa [base] using hf)⟩

theorem base_fibre (hp : 3≤p) (i : ℕ) (hi : i≤4) (c : ZMod mp) :
    ∑ l : Fin p,base T i (c+((q*l.val:ℕ):ZMod mp))=0 := by
  interval_cases i <;> apply Prod.ext
  · simpa [base,Prod.fst_sum] using cpack_fibre T.toTop c
  · simp [base,Prod.snd_sum]
  · simp [base,Prod.fst_sum]
  · simpa [base,Prod.snd_sum] using reg_fibre hp 1 c
  · simpa [base,Prod.fst_sum] using reg_fibre hp 1 c
  · simp [base,Prod.snd_sum]
  · simp [base,Prod.fst_sum]
  · simpa [base,Prod.snd_sum] using reg_fibre hp 2 c
  · simpa [base,Prod.fst_sum] using spack_fibre T.toTop c
  · simp [base,Prod.snd_sum]
theorem base_reflected_fibre (hp : 3≤p) (i : ℕ) (hi : i≤4) (c : ZMod mp) :
    ∑ l : Fin p,base T i (-(c+((q*l.val:ℕ):ZMod mp)))=0 := by
  interval_cases i <;> apply Prod.ext
  · rw [Prod.fst_sum]
    change ∑ l : Fin p,cpack T.toTop (-(c+((q*l.val:ℕ):ZMod mp)))=0
    simp_rw [cpack_reflect T.toTop]
    exact cpack_fibre T.toTop c
  · simp [base,Prod.snd_sum]
  · simp [base,Prod.fst_sum]
  · simpa [base,Prod.snd_sum] using reg_reflected_fibre hp 1 c
  · simpa [base,Prod.fst_sum] using reg_reflected_fibre hp 1 c
  · simp [base,Prod.snd_sum]
  · simp [base,Prod.fst_sum]
  · simpa [base,Prod.snd_sum] using reg_reflected_fibre hp 2 c
  · rw [Prod.fst_sum]
    change ∑ l : Fin p,spack T.toTop (-(c+((q*l.val:ℕ):ZMod mp)))=0
    simp_rw [spack_reflect T.toTop]
    rw [sum_neg_distrib,spack_fibre T.toTop,neg_zero]
  · simp [base,Prod.snd_sum]

def packed (hp : 3≤p) : Pack 1 h k G G := {
  f := base T
  cosine := by intro c; simp [base,cpack_reflect T.toTop]
  sine := by intro c; simp [base,spack_reflect T.toTop]
  zero_iff := base_zero T
  eq := base_eq T
  neg_eq := base_neg_eq T
  sector := by intro i hi c; interval_cases i <;> simp [base]
  fibre := base_fibre T hp
  fibre_reflected := base_reflected_fibre T hp
}

theorem finiteUniform_sixteenfold (hp : Nat.Prime p) :
    ∃ (Ts : List ℝ) (w : ℝ → ℝ), Ts ≠ [] ∧ (∀ tau ∈ Ts, 0 < tau) ∧
      (∀ tau ∈ Ts, 0 ≤ w tau) ∧ (Ts.map w).sum = 1 ∧
      ∀ i j : ZMod (16*mp),
        (Ts.map (fun tau => w tau * Complex.normSq (CyclePilotMatrix.evolution CyclePilotFourier.adj tau i j))).sum =
          1 / (16*mp : ℕ) := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hm : 3≤mp := hp3.trans (Nat.le_mul_of_pos_left _ q_pos)
  let χA : A→AddChar A Circle := piChar (N:=fun _ : Fin k => p)
  let χB : B→AddChar B Circle := prodChar (cyclicChar p) (cyclicChar 7)
  let χG : G→AddChar G Circle := prodChar χA χB
  have hsymA : ∀ a x : A,χA a x=χA x a := piChar_sym
  have hsepA : ∀ x : A,x≠0 → ∃ a,χA a x≠1 := piChar_sep
  have hsymB := prodChar_sym (cyclicChar p) (cyclicChar 7) (cyclicChar_sym p) (cyclicChar_sym 7)
  have hsepB := prodChar_sep (cyclicChar p) (cyclicChar 7) (cyclicChar_sym p) (cyclicChar_sym 7) (cyclicChar_sep p) (cyclicChar_sep 7)
  have hsymG := prodChar_sym χA χB hsymA hsymB
  have hsepG := prodChar_sep χA χB hsymA hsymB hsepA hsepB
  have hG : Fintype.card G=7*mp := by simp [Fintype.card_prod,ZMod.card]; ring
  have hsize : 1<Fintype.card G ∧ Fintype.card G<4*2^1*mp-1 := by rw [hG]; norm_num; omega
  exact finiteUniform_packed (packed (k:=k) (top7 hp) hp3) hp χG χG hsymG hsymG hsepG hsepG hsize hsize
#print axioms base_eq
#print axioms base_reflected_fibre
#print axioms finiteUniform_sixteenfold
end CyclePilotSixteenUAM
