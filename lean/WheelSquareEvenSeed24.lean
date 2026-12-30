import WheelSquareEvenSeedLaw

noncomputable section
namespace WheelSquareEvenSeed24
open scoped BigOperators
open Finset WheelSeedReadout WheelSquareEvenSeedLaw WheelOddFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def f (a:Fin 8) (j:ZMod 24) : ZMod 20 :=
  ((([[1,7,10,18,17,15,10,6,16,8,0,8,19,13,10,2,3,5,10,14,4,12,0,12],[1,13,11,15,12,15,12,12,11,2,1,17,19,7,9,5,8,5,8,8,9,18,19,3],[1,3,17,4,3,6,19,18,2,3,2,14,19,17,3,16,17,14,1,2,18,17,18,6],[1,12,1,0,7,7,7,18,6,15,6,18,19,8,19,0,13,13,13,2,14,5,14,2],[1,18,5,1,7,4,0,9,6,6,15,8,19,2,15,19,13,16,0,11,14,14,5,12],[1,8,17,12,14,11,5,5,13,3,8,13,19,12,3,8,6,9,15,15,7,17,12,7],[1,4,13,17,10,13,17,11,9,9,4,14,19,16,7,3,10,7,3,9,11,11,16,6],[1,19,6,10,6,9,1,19,5,10,15,9,19,1,14,10,14,11,19,1,15,10,5,11]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def units (x:Fin 8) : ℕ := ([1,5,7,11,13,17,19,23]:List ℕ)[x.val]!
def w (a:Fin 8) : ℕ := ([827,30942,64098,13780,41283,92212,14060,1998]:List ℕ)[a.val]!
def lagTable (a:Fin 8) (d:ZMod 24) : ℤ :=
  (([[116,20,10,-40,-30,20,0,40,0,0,10,0,50,0,10,0,0,40,0,20,-30,-40,10,20],[116,-2,-10,0,-10,0,10,0,-20,0,10,0,30,0,10,0,-20,0,10,0,-10,0,-10,-2],[116,20,10,0,10,0,10,-10,-20,-20,-10,0,-10,0,-10,-20,-20,-10,10,0,10,0,10,20],[116,-20,10,-20,10,-20,0,20,0,0,10,2,-30,2,10,0,0,20,0,-20,10,-20,10,-20],[116,20,20,20,-30,-20,0,-20,20,20,0,20,10,20,0,20,20,-20,0,-20,-30,20,20,20],[116,20,10,0,10,2,-10,0,10,0,-20,-20,-10,-20,-20,0,10,0,-10,2,10,0,10,20],[116,0,10,0,-10,-10,-10,-20,10,-10,-20,0,30,0,-20,-10,10,-20,-10,-10,-10,0,10,0],[116,-20,-40,20,-10,-20,40,-20,-10,20,-20,-20,70,-20,-20,20,-10,-20,40,-20,-10,20,-40,-20]]:List (List ℤ))[a.val]!).getD d.val 0
private theorem g0 : ∀ a:Fin 8,f a 0=1 := by decide
private theorem gu : ∀ x:Fin 8,(units x).Coprime 24 := by decide
private theorem mass : ∑ a:Fin 8,w a=259200 := by decide
private theorem fibre2 : ∀ a:Fin 8,∀ j:ZMod 24,∑ l:Fin 2,f a (j+(l:ℕ) • (12:ZMod 24))=0 := by decide
private theorem fibre3 : ∀ a:Fin 8,∀ j:ZMod 24,∑ l:Fin 3,f a (j+(l:ℕ) • (8:ZMod 24))=0 := by decide
private theorem fibres (a:Fin 8) (p:ℕ) (hp:p.Prime) (hd:p∣24) (j:ZMod 24) :
    ∑ l:Fin p,f a (j+(l:ℕ) • ((24/p:ℕ):ZMod 24))=0 := by
  have h : p∣(2*2*2*3:ℕ) := hd
  rcases hp.dvd_mul.mp h with hleft|hright
  · rcases hp.dvd_mul.mp hleft with hleft|hright
    · rcases hp.dvd_mul.mp hleft with hleft|hright
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hleft
        subst p
        exact fibre2 a j
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hright
        subst p
        exact fibre2 a j
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hright
      subst p
      exact fibre2 a j
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp hright
    subst p
    exact fibre3 a j

-- Individually checked exact integer certificate; do not expand
-- orbit rotations into large replays of the same lag arithmetic.
private theorem tab : ∀ a:Fin 8,∀ d:ZMod 24,lagInt (s:=5) (f a) d=lagTable a d := by decide
private theorem neg_table : ∀ d:ZMod 24,d≠0→
    ∑ a:Fin 8,(w a:ℤ)*∑ x:Fin 8,lagTable a ((units x:ZMod 24)*d)= if d.val%2=0 then -(259200:ℤ) else 0 := by decide
private theorem neg_cert (d:ZMod 24) (hd:d≠0) :
    ∑ a:Fin 8,(w a:ℤ)*∑ x:Fin 8,lagInt (s:=5) (f a) ((units x:ZMod 24)*d)= if d.val%2=0 then -(259200:ℤ) else 0 := by
  simp_rw [tab]
  exact neg_table d hd

theorem late (B:ℝ) (hB:0≤B) : lateLaw 24 B := by
  have hs : WheelPhaseLaw.q 24=(5:ℝ) :=
    WheelSquareBudget.square_q (by decide : 24+1=5^2)
  exact seed_lateLaw (m:=12) (s:=5) (by decide) hs B hB f units gu g0 fibres w 259200
    (by decide) mass (by decide) neg_cert

#print axioms late
end WheelSquareEvenSeed24
