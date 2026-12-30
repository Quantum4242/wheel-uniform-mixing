import CyclePilotCoreTailInduction

namespace CyclePilotCoreEnvelope

/-- The verified mean of the mixed exception sizes meets the exact
reciprocal envelope hypotheses, making the stored finite budget table
directly usable in an arbitrary prime introduction. -/
theorem next_le_envelope (p p₀ m m₀ ρ e E : ℚ)
    (hp : p₀≤p) (hm : m₀≤m) (hm0 : 1<m₀)
    (he0 : 0≤e) (he : e≤ρ) (hE : ρ≤E) (hgap : E=e+2)
    (hp0 : E<p₀) (hg : 0<p₀-(ρ+1/(p₀-E))-ρ) :
    nextReciprocal p m ρ (exceptionMean p ρ e E) ≤ B p₀ m₀ ρ E := by
  have hi := meanInterval p ρ e E he hE (hp0.trans_le hp)
  have hb := meanBound p p₀ ρ e E he hE hp0 hp hgap
  exact reciprocalBound p p₀ m m₀ ρ (exceptionMean p ρ e E)
    (ρ+1/(p₀-E)) hp hm hm0 (he0.trans he) (he0.trans hi.1) hb hg

/-- At the concrete tail, choosing adjacent odd exception sizes 7/9 or 9/11
(and indeed any adjacent bracket with E≤11) provides exactly the μ
obligations of the invariant step. -/
theorem tail_mean_step (m₀ m ρ e E : ℚ) (S : Finset ℕ) (L : TailState m₀ S m ρ)
    (p : ℕ) (hp : Nat.Prime p) (hp103 : 103≤p) (hnew : p∉S)
    (he0 : 0≤e) (he : e≤ρ) (hE : ρ≤E) (hgap : E=e+2) (hE11 : E≤11) :
    TailState m₀ (insert p S) (m*p) (nextReciprocal p m ρ (exceptionMean p ρ e E)) := by
  have hpR : (103:ℚ)≤p := by exact_mod_cast hp103
  have hi := meanInterval (p:ℚ) ρ e E he hE (by linarith)
  have hb := meanBound (p:ℚ) 103 ρ e E he hE (by linarith) hpR hgap
  have hd : (0:ℚ)<92 := by norm_num
  have hden : 92≤103-E := by linarith
  have hrecip : 1/(103-E)≤1/92 :=
    div_le_div_of_nonneg_left (by norm_num) hd hden
  exact tail_step m₀ m ρ (exceptionMean p ρ e E) S L p hp hp103 hnew
    (he0.trans hi.1) (by linarith)

#print axioms next_le_envelope
#print axioms tail_mean_step
end CyclePilotCoreEnvelope
