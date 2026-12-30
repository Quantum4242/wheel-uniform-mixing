import CyclePilotResiduePhysical

/-! Existence of the strict auxiliary modulus and modular unit reduction
of a signed-power-of-two integer harmonic mask. -/
open scoped BigOperators
namespace CyclePilotResidueBlock

theorem exists_auxiliary_modulus (M b : ℕ) (hM : M=2*b+1) (h5 : 5≤M) :
    ∃ L : ℕ, Odd L ∧ b<L ∧ L<M := by
  rcases Nat.even_or_odd b with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨b+1,⟨k,by omega⟩,by omega,by omega⟩
  · exact ⟨b+2,⟨k+1,by omega⟩,by omega,by omega⟩

theorem signed_power_two_unit {L : ℕ} [NeZero L] (ho : Odd L)
    (v : ℤ) (hv : ∃ k : ℕ, v=(2:ℤ)^k ∨ v= -((2:ℤ)^k)) :
    IsUnit (v:ZMod L) := by
  have h2 : IsUnit (2:ZMod L) :=
    (ZMod.isUnit_iff_coprime 2 L).mpr ho.coprime_two_left
  obtain ⟨k,hk|hk⟩ := hv
  · rw [hk,Int.cast_pow]
    simpa using h2.pow k
  · rw [hk,Int.cast_neg,Int.cast_pow]
    simpa using (h2.pow k).neg

variable {M N : ℕ} [NeZero M] [NeZero N] [NeZero (M*N)]
variable {F : Type*} [Fintype F] [DecidableEq F] [AddCommGroup F]

/-- Generic mixed-exponent lift, with no supplied tag modulus or
modular-unit hypotheses: the integer mask has signed powers of two. -/
theorem finiteUniform_mixed_exponent_lift
    (hN : 1<N) (hoN : Odd N) (hoM : Odd M) (hM5 : 5≤M)
    (hcard : Fintype.card F=N)
    (hcover : ∀ p : ℕ, Nat.Prime p → p∣M*N → p∣N)
    (G H : ZMod N→F) (v : ZMod N→ℤ)
    (hs : ∀ a, G (-a)=G a)
    (hGinj : ∀ a c, G a=G c → c=a ∨ c= -a)
    (hHinj : Function.Injective H)
    (hu : ∀ a, ∃ k : ℕ, v a=(2:ℤ)^k ∨ v a= -((2:ℤ)^k))
    (hG : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hv : ∀ p : ℕ, Nat.Prime p → p∣N → ∀ a,
      ∑ l : Fin p, v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    ∃ (T : List ℝ) (w : ℝ→ℝ), T≠[] ∧ (∀t∈T,0<t) ∧
      (∀t∈T,0≤w t) ∧ (T.map w).sum=1 ∧
      ∀ i j : ZMod (M*N),
        (T.map (fun t=>w t*Complex.normSq
          (CyclePilotMatrix.evolution CyclePilotFourier.adj t i j))).sum = 1/(M*N:ℕ) := by
  obtain ⟨b,hb⟩ := hoM
  have hM : M=2*b+1 := by omega
  obtain ⟨L,hoL,hbL,hLM⟩ := exists_auxiliary_modulus M b hM hM5
  letI : NeZero L := ⟨by omega⟩
  let v' : ZMod N→ZMod L := fun a=> (v a:ZMod L)
  have hu' (a : ZMod N) : IsUnit (v' a) := signed_power_two_unit hoL _ (hu a)
  have hv' (p : ℕ) (hp : Nat.Prime p) (hd : p∣N) (a : ZMod N) :
      ∑ l : Fin p, v' (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    have h := congrArg (fun x : ℤ => (x:ZMod L)) (hv p hp hd a)
    simpa only [v',Int.cast_sum,Int.cast_zero] using h
  exact finiteUniform_residue_label hN hoN b hM hM5 hbL hLM hcard hcover
    G H v' hs hGinj hHinj hu' hG hH hv'

#print axioms exists_auxiliary_modulus
#print axioms signed_power_two_unit
#print axioms finiteUniform_mixed_exponent_lift
end CyclePilotResidueBlock

