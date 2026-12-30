import WheelSquarefree
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

noncomputable section
open scoped NumberField
open Ideal
namespace WheelClockArithmetic

/-- An unramified prime of a number field has the same valuation on
rational integers as the original rational prime. An odd valuation rules
out a square root in that field. -/
theorem nonsquare_of_unramified_odd {K : Type*} [Field K] [NumberField K]
    {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime)
    (hv : ¬ Even (d.factorization p)) (hu : ¬ (p:ℤ) ∣ NumberField.discr K)
    (x : K) (hx : x^2 = (d:K)) : False := by
  classical
  have hpZ : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hP0 : P ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpZ.ne_zero
  haveI : P.IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (inferInstance : P.IsPrime) hP0
  obtain ⟨Q,hQmax,hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 K) P
  letI : Q.IsMaximal := hQmax
  letI : Q.LiesOver P := hQover
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q
  have hQprime := Ideal.prime_of_isPrime hQ0 (inferInstance : Q.IsPrime)
  have hPprime := Ideal.prime_of_isPrime hP0 (inferInstance : P.IsPrime)
  have hr := (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hpZ).mp hu
  have hidx : P.ramificationIdx' Q = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P Q hP0]
    exact hr.ramificationIdx_eq_one hQover
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (n:=2) (by decide) (by rw [hx]; exact isIntegral_natCast d)
  let y : 𝓞 K := ⟨x,hi⟩
  have hy : y^2 = (d:𝓞 K) := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow, map_natCast]; exact hx
  have hy0 : y ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hy
    exact hd (by exact_mod_cast hy.symm)
  let D : Ideal ℤ := Ideal.span {(d:ℤ)}
  have hD0 : D ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hd)
  have he := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (w:=Q) hD0 hPprime.irreducible hQprime.irreducible hQ0
  rw [hidx, Nat.cast_one, one_mul] at he
  have hleft : D.map (algebraMap ℤ (𝓞 K)) = (Ideal.span {y})^2 := by
    dsimp only [D]; rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow,hy]
    simp
  have hdval : emultiplicity P D = (d.factorization p:ENat) := by
    dsimp only [P,D]; rw [Ideal.emultiplicity_span_eq_emultiplicity,Int.natCast_emultiplicity,
      (FiniteMultiplicity.of_prime_left hp.prime hd).emultiplicity_eq_multiplicity,
      ← Nat.factorization_def d hp]
  rw [hleft,hdval,emultiplicity_pow hQprime,
    (FiniteMultiplicity.of_prime_left hQprime (Ideal.span_singleton_eq_bot.not.mpr hy0)).emultiplicity_eq_multiplicity,
    ← ENat.natCast_mul] at he
  exact hv ⟨multiplicity Q (Ideal.span {y}), by have hh := ENat.natCast_inj.mp he; omega⟩

/-- A cyclotomic extension of conductor n cannot contain a square
root of a nonsquare positive integer coprime to n. -/
theorem cyclotomic_nonsquare {n d : ℕ} [NeZero n] {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {n} ℚ K] (hd : ¬ IsSquare d) (hc : n.Coprime d)
    (x : K) (hx : x^2 = d) : False := by
  classical
  letI : NumberField K := IsCyclotomicExtension.numberField {n} ℚ K
  have hd0 : d ≠ 0 := by intro h; subst d; exact hd (by simp)
  rw [Nat.isSquare_iff_even_factorization] at hd
  push_neg at hd
  obtain ⟨p,hp,hv⟩ := hd
  have hpd : p ∣ d := by
    by_contra h
    have hz := (Nat.factorization_eq_zero_iff d p).mpr (Or.inr (Or.inl h))
    exact (by simpa [hz] using hv : False)
  have hpn : ¬ p ∣ n := by
    intro h
    have hh := Nat.dvd_gcd h hpd
    rw [hc] at hh
    exact hp.not_dvd_one hh
  have hunr : ¬ (p:ℤ) ∣ NumberField.discr K := by
    intro h
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast,IsCyclotomicExtension.Rat.natAbs_discr n K] at h'
    exact hpn (hp.dvd_of_dvd_pow (h'.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd n))))
  exact nonsquare_of_unramified_odd hd0 hp (by rcases hv with ⟨k,hk⟩; rintro ⟨j,hj⟩; omega) hunr x hx

#print axioms nonsquare_of_unramified_odd
#print axioms cyclotomic_nonsquare
open CyclePilotCharacterWindow CyclePilotCorrelation WheelPhaseLaw WheelLabelLaw WheelCycleLift
open IntermediateField Finset
open scoped BigOperators

/-- Genuine wheel clock coefficient vanishes in every integer spectral
relation if the number of vertices is nonsquare. -/
theorem clock_sound {n : ℕ} [NeZero n] (hn : ¬ IsSquare (n+1)) :
    sound frequencies (qtag (n:=n)) := by
  classical
  intro w hw
  by_contra ht
  let ζ := CyclePilotProjection.chi (1:ZMod n)
  let K := ℚ⟮ζ⟯
  have hζ : IsPrimitiveRoot ζ n := CyclePilotProjection.chi_one_primitive
  letI : IsCyclotomicExtension {n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hroot (j : ZMod n) : CyclePilotProjection.chi j ∈ K := by
    rw [← ZMod.natCast_zmod_val j, ← CyclePilotProjection.chi_one_pow]
    change ζ ^ j.val ∈ K; exact K.pow_mem (mem_adjoin_simple_self ℚ ζ) j.val
  have hlam (j : ZMod n) : (lam j:ℂ) ∈ K := by
    rw [← eigenvalue_real]
    exact K.add_mem (hroot j) (hroot (-j))
  have hfreq : (freq lam (doubledWord w):ℂ) ∈ K := by
    unfold freq
    push_cast
    exact K.sum_mem (fun j _ => K.mul_mem (K.intCast_mem _) (hlam j))
  have he := freq_doubled w
  rw [hw] at he
  have he' : (freq lam (doubledWord w):ℂ) =
      -2*(q n:ℂ)*((tag qtag w:ℤ):ℂ) := by exact_mod_cast (show freq lam (doubledWord w) =
        -2*q n*((tag qtag w:ℤ):ℝ) by rw [he]; ring)
  have hqmem : (q n:ℂ) ∈ K := by
    have hd : (-2*((tag qtag w:ℤ):ℂ)) ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      exact_mod_cast ht
    have hdiv := K.div_mem hfreq (K.mul_mem (K.intCast_mem (-2)) (K.intCast_mem (tag qtag w)))
    convert hdiv using 1
    rw [he']
    field_simp <;> push_cast <;> ring
  let x : K := ⟨(q n:ℂ),hqmem⟩
  have hx : x^2 = (n+1:ℕ) := by
    apply Subtype.ext
    change (q n:ℂ)^2 = ((n+1:ℕ):ℂ)
    exact_mod_cast (show q n^2 = ((n+1:ℕ):ℝ) by simp [q,Real.sq_sqrt (by positivity : 0≤(n:ℝ)+1)])
  exact cyclotomic_nonsquare hn (by exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)) x hx

theorem squarefree_composite_nonsquare {n : ℕ} [NeZero n]
    (hn:9≤n) (ho:Odd n) (hsq:Squarefree n) (hcomp:¬Nat.Prime n)
    (hmin:∀ p:ℕ,Nat.Prime p→p∣n→5≤p)
    (hns:¬IsSquare (n+1)) (B:ℝ) (hB:0≤B) :
    ∃ (J : Type) (_ : Fintype J) (t w:J→ℝ), Fintype.card J≤n/2+1 ∧
      Function.Injective t ∧ (∀ k,B<t k) ∧ (∀ k,0<w k) ∧ (∑ k,w k=1) ∧
      ∀ i j:WheelSpectrum.V n,(∑ k,w k*Complex.normSq (CyclePilotMatrix.evolution
        (WheelSpectrum.H : Matrix (WheelSpectrum.V n) (WheelSpectrum.V n) ℂ) (t k) i j))=1/(n+1:ℝ) :=
  WheelSquarefree.squarefree_composite_from_clock hn ho hsq hcomp hmin B hB (clock_sound hns)

#print axioms clock_sound
#print axioms squarefree_composite_nonsquare
end WheelClockArithmetic

