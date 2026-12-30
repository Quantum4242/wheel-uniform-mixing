import WheelSeedReadout
import WheelOddFamilies

noncomputable section
namespace WheelOddSeed35
open scoped BigOperators
open Finset WheelSeedReadout WheelOddFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def f (a:Fin 4) (j:ZMod 35) : ZMod 24 :=
  ((([[1,21,10,9,10,19,11,21,6,5,4,0,0,4,7,18,8,0,9,13,0,4,22,18,12,23,5,13,15,5,7,23,6,11,20],[1,19,15,20,18,11,7,5,19,0,2,7,3,23,7,5,12,23,15,21,0,13,9,5,10,13,21,22,22,20,16,17,19,16,20],[1,12,17,2,8,5,13,17,11,17,8,12,9,22,18,19,10,8,0,14,15,11,16,8,8,4,16,5,1,14,20,22,0,4,17],[1,3,11,17,17,17,4,2,22,0,15,18,12,3,13,21,22,9,10,3,9,9,7,10,20,4,5,8,23,19,5,11,23,11,0]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def units (x:Fin 24) : ℕ := ([1,2,3,4,6,8,9,11,12,13,16,17,18,19,22,23,24,26,27,29,31,32,33,34]:List ℕ)[x.val]!
def w (a:Fin 4) : ℕ := ([16307,73754,119612,31815]:List ℕ)[a.val]!
def lagTable (a:Fin 4) (d:ZMod 35) : ℤ :=
  (([[205,-6,-18,18,18,6,-6,-6,28,6,6,6,-6,6,30,-18,-6,42,42,-6,-18,30,6,-6,6,6,6,28,-6,-6,6,18,18,-18,-6],[205,30,8,-6,-30,-18,-18,-18,-30,-18,-6,30,6,30,6,-6,6,-6,-6,6,-6,6,30,6,30,-6,-18,-30,-18,-18,-18,-30,-6,8,30],[205,6,-6,-6,6,6,-18,-18,6,-18,-6,-30,6,6,6,18,-6,6,6,-6,18,6,6,6,-30,-6,-18,6,-18,-18,6,6,-6,-6,6],[205,-30,18,18,6,6,6,42,-6,42,4,-6,42,6,18,-6,30,4,4,30,-6,18,6,42,-6,4,42,-6,42,6,6,6,18,18,-30]]:List (List ℤ))[a.val]!).getD d.val 0
theorem g0 : ∀ a:Fin 4,f a 0=1 := by decide
theorem gu : ∀ x:Fin 24,(units x).Coprime 35 := by decide
theorem mass : ∑ a:Fin 4,w a=241488 := by decide
theorem fibre5 : ∀ a:Fin 4,∀ j:ZMod 35,∑ l:Fin 5,f a (j+(l:ℕ) • (7:ZMod 35))=0 := by decide
theorem fibre7 : ∀ a:Fin 4,∀ j:ZMod 35,∑ l:Fin 7,f a (j+(l:ℕ) • (5:ZMod 35))=0 := by decide
theorem fibres (a:Fin 4) (p:ℕ) (hp:p.Prime) (hd:p∣35) (j:ZMod 35) :
    ∑ l:Fin p,f a (j+(l:ℕ) • ((35/p:ℕ):ZMod 35))=0 := by
  have h : p∣(5*7:ℕ) := hd
  rcases hp.dvd_mul.mp h with hleft|hright
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 5)).mp hleft
    subst p
    exact fibre5 a j
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 7)).mp hright
    subst p
    exact fibre7 a j

-- Individually checked exact integer certificate; do not expand
-- orbit rotations into large replays of the same lag arithmetic.
theorem tab : ∀ a:Fin 4,∀ d:ZMod 35,lagInt (s:=6) (f a) d=lagTable a d := by decide
theorem neg_table : ∀ d:ZMod 35,d≠0→
    ∑ a:Fin 4,(w a:ℤ)*∑ x:Fin 24,lagTable a ((units x:ZMod 35)*d)= -(241488:ℤ) := by decide
theorem neg_cert (d:ZMod 35) (hd:d≠0) :
    ∑ a:Fin 4,(w a:ℤ)*∑ x:Fin 24,lagInt (s:=6) (f a) ((units x:ZMod 35)*d)= -(241488:ℤ) := by
  simp_rw [tab]
  exact neg_table d hd

#print axioms neg_cert
#print axioms fibres
end WheelOddSeed35
