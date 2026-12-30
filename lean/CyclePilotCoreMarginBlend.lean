import CyclePilotCoreFiniteRetarget

noncomputable section
namespace CyclePilotCoreFiniteRetarget
open scoped BigOperators ComplexConjugate
open Finset
variable {m : ℕ} [NeZero m] [NeZero (2*m)]
variable {J K : Type} [Fintype J] [Fintype K] {δ₁ δ₂ : ℝ} {powers : Finset ℤ}

private def mixW (A : FiniteMarginLaw m J δ₁ powers) (B : FiniteMarginLaw m K δ₂ powers)
    (θ : ℝ) : J⊕K→ℝ := Sum.elim (fun a=>θ*A.weight a) (fun a=>(1-θ)*B.weight a)

private def mixZ (A : FiniteMarginLaw m J δ₁ powers) (B : FiniteMarginLaw m K δ₂ powers) :
    J⊕K→ZMod m→Circle := Sum.elim A.phase B.phase

private theorem mixMoment (A : FiniteMarginLaw m J δ₁ powers)
    (B : FiniteMarginLaw m K δ₂ powers) (θ : ℝ) (f : (ZMod m→Circle)→ℂ) :
    ∑ a : J⊕K, (mixW A B θ a:ℂ)*f (mixZ A B a) =
      (θ:ℂ)*(∑ a,(A.weight a:ℂ)*f (A.phase a))+
      ((1-θ:ℝ):ℂ)*(∑ a,(B.weight a:ℂ)*f (B.phase a)) := by
  rw [Fintype.sum_sum_type]
  simp only [mixW,mixZ,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,mul_assoc,← mul_sum]

/-- Convex combinations preserve physical phase legality and every
specified distinguished moment, with affine ordinary-row margin. -/
def blend (A : FiniteMarginLaw m J δ₁ powers) (B : FiniteMarginLaw m K δ₂ powers)
    (θ : ℝ) (hθ : 0≤θ) (hθ1 : θ≤1) :
    FiniteMarginLaw m (J⊕K) (θ*δ₁+(1-θ)*δ₂) powers where
  weight := mixW A B θ
  phase := mixZ A B
  nonneg := by
    rintro (a|b)
    · exact mul_nonneg hθ (A.nonneg a)
    · exact mul_nonneg (sub_nonneg.mpr hθ1) (B.nonneg b)
  mass := by
    rw [Fintype.sum_sum_type]
    simp only [mixW,Sum.elim_inl,Sum.elim_inr,← mul_sum,A.mass,B.mass,mul_one]
    ring
  legal := by rintro (a|b); exact A.legal a; exact B.legal b
  reflect := by rintro (a|b) j; exact A.reflect a j; exact B.reflect b j
  difference := by
    intro h hh
    change ∑ a : J⊕K,(mixW A B θ a:ℂ)*(∑ j,(mixZ A B a (j+h):ℂ)*conj (mixZ A B a j:ℂ))=_
    rw [mixMoment A B θ (fun z=>∑ j,(z (j+h):ℂ)*conj (z j:ℂ)),A.difference h hh,B.difference h hh]
    push_cast
    ring
  anomalous := by
    intro h
    change ∑ a : J⊕K,(mixW A B θ a:ℂ)*(∑ j,(mixZ A B a (j+h):ℂ)*(mixZ A B a j:ℂ))=_
    rw [mixMoment A B θ (fun z=>∑ j,(z (j+h):ℂ)*(z j:ℂ)),A.anomalous h,B.anomalous h]
    ring
  distinguished := by
    intro k hk
    change ∑ a : J⊕K,(mixW A B θ a:ℂ)*((mixZ A B a ((m/3:ℕ):ZMod m)^k:Circle):ℂ)=_
    rw [mixMoment A B θ (fun z=>((z ((m/3:ℕ):ZMod m)^k:Circle):ℂ)), A.distinguished k hk, B.distinguished k hk]
    ring

/-- Retarget to any smaller nonnegative strict margin, maintaining the
finite power obligations selected for the next prime introduction. -/
theorem retarget (hm : Odd m) (A : FiniteMarginLaw m J δ₁ powers)
    (hp : ∀k∈powers,k≠0) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤δ₁) :
    ∃ n : ℕ, Nonempty (FiniteMarginLaw m (J⊕(Fin n×Fin 2)) δ powers) := by
  obtain ⟨n,⟨B⟩⟩ := finite_reference hm powers hp
  let θ := (δ+1)/(δ₁+1)
  have hpos : 0<δ₁+1 := by linarith
  have hθ : 0≤θ := div_nonneg (by linarith) hpos.le
  have hθ1 : θ≤1 := (div_le_one hpos).2 (by linarith)
  have he : θ*δ₁+(1-θ)*(-1)=δ := by
    dsimp [θ]
    field_simp
    ring
  exact ⟨n,⟨he ▸ blend A B θ hθ hθ1⟩⟩

#print axioms blend
#print axioms retarget
end CyclePilotCoreFiniteRetarget
