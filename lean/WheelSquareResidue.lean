import WheelSquareBudget
noncomputable section
namespace WheelSquareResidue
open scoped BigOperators
open Finset CyclePilotCharacterWindow CyclePilotCorrelation WheelPhaseLaw WheelOddFamilies WheelCycleLift
open CyclePilotProjection CyclePilotAxis CyclePilotPrimeList CyclePilotTuple CyclePilotFullRootLabel
open CyclePilotRadical CyclePilotResidueBlock WheelSquareBudget WheelSquareLaw
theorem small_modulus (M b:ℕ) (hM:M=2*b+1) (h5:5≤M) :
    ∃ L:ℕ,Odd L∧b<L∧L<M∧7*L≤5*M := by
  rcases Nat.even_or_odd b with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨b+1,⟨k,by omega⟩,by omega,by omega,by omega⟩
  · exact ⟨b+2,⟨k+1,by omega⟩,by omega,by omega,by omega⟩

theorem square_from_harmonic {n s l:ℕ} [NeZero n] [NeZero s] {F:Type} [Fintype F] [DecidableEq F] [AddCommGroup F]
    (ho:Odd n) (hn:9≤n) (hs:12≤s) (he:s=2*l+2) (hNsq:n+1=s^2) (B:ℝ) (hB:0≤B)
    (f:ZMod n→F) (href:∀ j,f (-j)=f j)
    (hf:∀ p:ℕ,Nat.Prime p→p∣n→∀ j,∑ l:Fin p,f (j+(l:ℕ) • ((n/p:ℕ):ZMod n))=0)
    (hsep:∀ i j:ZMod n,i≠0→j≠0→i≠j→i≠ -j→f i≠f j)
    (hoF:Odd (Fintype.card F)) (hm:1<Fintype.card F) (hmn:Fintype.card F+2*(s-1)≤n) :
    lateLaw n B := by
  have hf' : sound lam f := by
    intro v hv
    apply real_relation_all_orders (by omega : 1<n) v f _ href hf
    · intro j hj
      exact False.elim (odd_eigenvalue_ne_zero ho j hj)
    · simp only [freq] at hv
      simp only [eigenvalue_real]
      exact_mod_cast hv
  exact square_from_labels ho hn he (by omega) (square_q hNsq) f hf' hoF hsep hm
    (real_budget hs he hNsq hmn) B hB

theorem square_residue_lateLaw {M N s l:ℕ} [NeZero M] [NeZero N] [NeZero (M*N)] [NeZero s]
    {F:Type} [Fintype F] [DecidableEq F] [AddCommGroup F]
    (hN:1<N) (hoN:Odd N) (hoM:Odd M) (hM5:5≤M) (hsq:Squarefree N)
    (hs:12≤s) (he:s=2*l+2) (hNsq:M*N+1=s^2) (B:ℝ) (hB:0≤B)
    (hcard:Fintype.card F=N)
    (hcover:∀ p:ℕ,Nat.Prime p→p∣M*N→p∣N)
    (G H:ZMod N→F) (href:∀ a,G (-a)=G a)
    (hGinj:∀ a c,a≠0→c≠0→G a=G c→c=a∨c= -a) (hHinj:Function.Injective H)
    (hG:∀ p:ℕ,Nat.Prime p→p∣N→∀ a,∑ l:Fin p,G (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0)
    (hH:∀ p:ℕ,Nat.Prime p→p∣N→∀ a,∑ l:Fin p,H (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0) :
    lateLaw (M*N) B := by
  classical
  obtain ⟨b,hb⟩ := hoM
  have hM : M=2*b+1 := by omega
  obtain ⟨L,hoL,hbL,hLM,hLratio⟩ := small_modulus M b hM hM5
  letI : NeZero L := ⟨by omega⟩
  let v : ZMod N→ZMod L := fun a=>(rootIntegerMask a:ℤ)
  have hu (a:ZMod N) : IsUnit (v a) :=
    signed_power_two_unit hoL _ (rootIntegerMask_signed hoN a)
  have hv (p:ℕ) (hp:Nat.Prime p) (hd:p∣N) (a:ZMod N) :
      ∑ l:Fin p,v (a+(l:ℕ) • ((N/p:ℕ):ZMod N))=0 := by
    have h := congrArg (fun x:ℤ=>(x:ZMod L)) (rootIntegerMask_fibre_zero hsq p hp hd a)
    simpa only [v,Int.cast_sum,Int.cast_zero] using h
  let f : ZMod (M*N)→F×ZMod L := residueLabel b G H v
  have hF : Fintype.card (F×ZMod L)=N*L := by simp [hcard]
  have hmin : 3≤N := by obtain ⟨k,hk⟩ := hoN; omega
  have hratio : 7*Fintype.card (F×ZMod L)≤5*(M*N) := by
    rw [hF]
    calc
      7*(N*L)=N*(7*L) := by ring
      _ ≤ N*(5*M) := Nat.mul_le_mul_left N hLratio
      _ = 5*(M*N) := by ring
  have hsize : 7*(s-1)≤M*N := by
    rw [← adjacent_factors (by omega) hNsq,mul_comm 7]
    exact Nat.mul_le_mul_left (s-1) (by omega)
  have hbudget : Fintype.card (F×ZMod L)+2*(s-1)≤M*N := by omega
  have hp : 9≤M*N := by nlinarith
  apply square_from_harmonic ((show Odd M from ⟨b,by omega⟩).mul hoN) hp hs he hNsq B hB f
    (residueLabel_reflect b hM G H v href) _ _ _ _ hbudget
  · intro p hp hd j
    have hd' := hcover p hp hd
    exact residueLabel_fibre_zero b G H v p hd' (hG p hp hd') (hH p hp hd') (hv p hp hd') j
  · intro i j hi hj hij hij' he
    rcases residueLabel_separates_nonzero b hM hbL G H v href hGinj hHinj hu i j hi hj he with h|h
    · exact hij h.symm
    · exact hij' (by rw [h,_root_.neg_neg])
  · rw [hF]; exact hoN.mul hoL
  · rw [hF]; have : 0<L := Nat.pos_of_ne_zero (NeZero.ne L); nlinarith

theorem square_radical_coordinate {n s l:ℕ} [NeZero n] [NeZero s]
    (hn:1<n) (ho:Odd n) (hM:5≤excess n)
    (hs:12≤s) (he:s=2*l+2) (hNsq:n+1=s^2) (B:ℝ) (hB:0≤B)
    (G:Coordinates (radical n)→Coordinates (radical n))
    (href:∀ x,G (fun i=> -x i)=G x)
    (hi:∀ x y,G x=G y→y=x∨y=(fun i=> -x i))
    (hG:∀ x i,∑ y:ZMod i.val,G (Function.update x i y)=0) : lateLaw n B := by
  classical
  letI : NeZero (excess n) := ⟨by omega⟩
  letI : NeZero (excess n*radical n) := ⟨by rw [excess_mul_radical]; exact NeZero.ne n⟩
  have hc (p:ℕ) (hp:Nat.Prime p) (hd:p∣excess n*radical n) : p∣radical n := by
    rw [excess_mul_radical] at hd
    exact radical_prime_cover (NeZero.ne n) hp hd
  apply (lateLaw_congr (excess_mul_radical n) B).mp
  apply square_residue_lateLaw (radical_gt_one hn) (radical_odd ho) (excess_odd ho) hM
    (radical_squarefree n) hs he (by rwa [excess_mul_radical]) B hB
    (coordinates_card (radical_squarefree n)) hc (fun a=>G (primeCoordinates a)) actualH
    _ _ (actualH_injective (radical_odd ho) (radical_squarefree n)) _
    (actualH_fibre_zero (radical_odd ho) (radical_squarefree n))
  · intro a
    change G (axisPoint primeAxis_dvd (-a))=G (axisPoint primeAxis_dvd a)
    rw [axisPoint_neg,href]
  · intro a c _ _ h
    exact axis_label_reflection_injective primeAxis_dvd (radical_squarefree n) primeAxis_cover G hi a c h
  · intro p hp hd a
    obtain ⟨i,hi'⟩ := primeAxis_cover p hp hd
    subst p
    exact axis_label_fibre_zero primeAxis_dvd primeAxis_prime Subtype.val_injective
      (fun i=>Nat.squarefree_iff_prime_squarefree.mp (radical_squarefree n) _ (primeAxis_prime i))
      G hG i a

theorem square_all_large_excess {n s l:ℕ} [NeZero n] [NeZero s]
    (hn:1<n) (ho:Odd n) (hM:5≤excess n) (hs:12≤s) (he:s=2*l+2) (hNsq:n+1=s^2)
    (hmin:∀ p:ℕ,Nat.Prime p→p∣n→5≤p) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨G,href,hi,hG⟩ := same_coordinate_label (N:=radical n) (radical_gt_one hn)
    (fun p hp hd=>hmin p hp (hd.trans (radical_dvd n)))
  exact square_radical_coordinate hn ho hM hs he hNsq B hB G href hi hG

theorem square_ternary_excess {n s l:ℕ} [NeZero n] [NeZero s]
    (hn:1<n) (ho:Odd n) (hM:5≤excess n) (hs:12≤s) (he:s=2*l+2) (hNsq:n+1=s^2)
    (h3:3∣n) (hother:∃p:ℕ,Nat.Prime p∧p∣n∧5≤p) (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨p,hp,hpd,hp5⟩ := hother
  have h3r := radical_prime_cover (NeZero.ne n) (by decide : Nat.Prime 3) h3
  have hpr := radical_prime_cover (NeZero.ne n) hp hpd
  obtain ⟨G,href,hi,hG⟩ := same_ternary_coordinate_label (N:=radical n)
    (radical_odd ho) h3r ⟨p,hp,hpr,hp5⟩
  exact square_radical_coordinate hn ho hM hs he hNsq B hB G href hi hG


#print axioms small_modulus
#print axioms square_residue_lateLaw
#print axioms square_radical_coordinate
#print axioms square_all_large_excess
#print axioms square_ternary_excess
end WheelSquareResidue
